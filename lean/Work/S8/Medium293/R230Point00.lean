import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor00
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor01
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor02
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor03
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor04
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor05
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor06
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R230Cofactor07
import RowWheel
import S8.Medium293.R230Ledger
import S9High.Substep
import SmoothPrices.Restore

namespace ClosedCusp.Medium293Row230.Point0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s1_0 := job1.block.steps[0]'(by decide +kernel)
theorem s1_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_0 :=
  S8FlexTree.price_substep r job1 _ s1_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J1K0End5MixedD2.paid pe)
def s1_1 := job1.block.steps[1]'(by decide +kernel)
theorem s1_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_1 :=
  S8FlexTree.price_substep r job1 _ s1_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J1K0End5MixedD2.paid pe)
def s1_2 := job1.block.steps[2]'(by decide +kernel)
theorem s1_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_2 :=
  S8FlexTree.price_substep r job1 _ s1_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J1K0End5MixedD2.paid pe)
def s1_3 := job1.block.steps[3]'(by decide +kernel)
theorem s1_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_3 :=
  S8FlexTree.price_substep r job1 _ s1_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J1K0End5MixedD2.paid pe)
def s1_4 := job1.block.steps[4]'(by decide +kernel)
theorem s1_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_4 :=
  S8FlexTree.price_substep r job1 _ s1_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J1K0End5MixedD2.paid pe)
def s1_5 := job1.block.steps[5]'(by decide +kernel)
theorem s1_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_5 :=
  S8FlexTree.price_substep r job1 _ s1_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J1K0End5MixedD2.paid pe)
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
  S8FlexTree.price_substep r job2 _ s2_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K0End5MixedD2.paid pe)
def s2_1 := job2.block.steps[1]'(by decide +kernel)
theorem s2_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_1 :=
  S8FlexTree.price_substep r job2 _ s2_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K0End5MixedD2.paid pe)
def s2_2 := job2.block.steps[2]'(by decide +kernel)
theorem s2_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_2 :=
  S8FlexTree.price_substep r job2 _ s2_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K0End5MixedD2.paid pe)
def s2_3 := job2.block.steps[3]'(by decide +kernel)
theorem s2_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_3 :=
  S8FlexTree.price_substep r job2 _ s2_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K0End5MixedD2.paid pe)
def s2_4 := job2.block.steps[4]'(by decide +kernel)
theorem s2_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_4 :=
  S8FlexTree.price_substep r job2 _ s2_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K0End5MixedD2.paid pe)
def s2_5 := job2.block.steps[5]'(by decide +kernel)
theorem s2_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_5 :=
  S8FlexTree.price_substep r job2 _ s2_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K0End5MixedD2.paid pe)
def s2_6 := job2.block.steps[6]'(by decide +kernel)
theorem s2_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_6 :=
  S8FlexTree.price_substep r job2 _ s2_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K6End8MixedD2.paid pe)
def s2_7 := job2.block.steps[7]'(by decide +kernel)
theorem s2_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_7 :=
  S8FlexTree.price_substep r job2 _ s2_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K6End8MixedD2.paid pe)
def s2_8 := job2.block.steps[8]'(by decide +kernel)
theorem s2_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_8 :=
  S8FlexTree.price_substep r job2 _ s2_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J2K6End8MixedD2.paid pe)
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
  S8FlexTree.price_substep r job3 _ s3_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K0End5MixedD2.paid pe)
def s3_1 := job3.block.steps[1]'(by decide +kernel)
theorem s3_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_1 :=
  S8FlexTree.price_substep r job3 _ s3_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K0End5MixedD2.paid pe)
def s3_2 := job3.block.steps[2]'(by decide +kernel)
theorem s3_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_2 :=
  S8FlexTree.price_substep r job3 _ s3_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K0End5MixedD2.paid pe)
def s3_3 := job3.block.steps[3]'(by decide +kernel)
theorem s3_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_3 :=
  S8FlexTree.price_substep r job3 _ s3_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K0End5MixedD2.paid pe)
def s3_4 := job3.block.steps[4]'(by decide +kernel)
theorem s3_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_4 :=
  S8FlexTree.price_substep r job3 _ s3_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K0End5MixedD2.paid pe)
def s3_5 := job3.block.steps[5]'(by decide +kernel)
theorem s3_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_5 :=
  S8FlexTree.price_substep r job3 _ s3_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K0End5MixedD2.paid pe)
def s3_6 := job3.block.steps[6]'(by decide +kernel)
theorem s3_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_6 :=
  S8FlexTree.price_substep r job3 _ s3_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K6End9MixedD2.paid pe)
def s3_7 := job3.block.steps[7]'(by decide +kernel)
theorem s3_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_7 :=
  S8FlexTree.price_substep r job3 _ s3_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K6End9MixedD2.paid pe)
def s3_8 := job3.block.steps[8]'(by decide +kernel)
theorem s3_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_8 :=
  S8FlexTree.price_substep r job3 _ s3_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K6End9MixedD2.paid pe)
def s3_9 := job3.block.steps[9]'(by decide +kernel)
theorem s3_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_9 :=
  S8FlexTree.price_substep r job3 _ s3_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J3K6End9MixedD2.paid pe)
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
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K0End5MixedD2.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K0End5MixedD2.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K0End5MixedD2.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K0End5MixedD2.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K0End5MixedD2.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K0End5MixedD2.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K6End11MixedD2.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K6End11MixedD2.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K6End11MixedD2.paid pe)
def s4_9 := job4.block.steps[9]'(by decide +kernel)
theorem s4_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_9 :=
  S8FlexTree.price_substep r job4 _ s4_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K6End11MixedD2.paid pe)
def s4_10 := job4.block.steps[10]'(by decide +kernel)
theorem s4_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_10 :=
  S8FlexTree.price_substep r job4 _ s4_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K6End11MixedD2.paid pe)
def s4_11 := job4.block.steps[11]'(by decide +kernel)
theorem s4_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_11 :=
  S8FlexTree.price_substep r job4 _ s4_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K6End11MixedD2.paid pe)
def s4_12 := job4.block.steps[12]'(by decide +kernel)
theorem s4_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_12 :=
  S8FlexTree.price_substep r job4 _ s4_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K12End17MixedD2.paid pe)
def s4_13 := job4.block.steps[13]'(by decide +kernel)
theorem s4_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_13 :=
  S8FlexTree.price_substep r job4 _ s4_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K12End17MixedD2.paid pe)
def s4_14 := job4.block.steps[14]'(by decide +kernel)
theorem s4_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_14 :=
  S8FlexTree.price_substep r job4 _ s4_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K12End17MixedD2.paid pe)
def s4_15 := job4.block.steps[15]'(by decide +kernel)
theorem s4_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_15 :=
  S8FlexTree.price_substep r job4 _ s4_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K12End17MixedD2.paid pe)
def s4_16 := job4.block.steps[16]'(by decide +kernel)
theorem s4_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_16 :=
  S8FlexTree.price_substep r job4 _ s4_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K12End17MixedD2.paid pe)
def s4_17 := job4.block.steps[17]'(by decide +kernel)
theorem s4_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_17 :=
  S8FlexTree.price_substep r job4 _ s4_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K12End17MixedD2.paid pe)
def s4_18 := job4.block.steps[18]'(by decide +kernel)
theorem s4_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_18 :=
  S8FlexTree.price_substep r job4 _ s4_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K18End23MixedD2.paid pe)
def s4_19 := job4.block.steps[19]'(by decide +kernel)
theorem s4_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_19 :=
  S8FlexTree.price_substep r job4 _ s4_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K18End23MixedD2.paid pe)
def s4_20 := job4.block.steps[20]'(by decide +kernel)
theorem s4_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_20 :=
  S8FlexTree.price_substep r job4 _ s4_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K18End23MixedD2.paid pe)
def s4_21 := job4.block.steps[21]'(by decide +kernel)
theorem s4_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_21 :=
  S8FlexTree.price_substep r job4 _ s4_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K18End23MixedD2.paid pe)
def s4_22 := job4.block.steps[22]'(by decide +kernel)
theorem s4_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_22 :=
  S8FlexTree.price_substep r job4 _ s4_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K18End23MixedD2.paid pe)
def s4_23 := job4.block.steps[23]'(by decide +kernel)
theorem s4_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_23 :=
  S8FlexTree.price_substep r job4 _ s4_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K18End23MixedD2.paid pe)
def s4_24 := job4.block.steps[24]'(by decide +kernel)
theorem s4_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_24 :=
  S8FlexTree.price_substep r job4 _ s4_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K24End29MixedD2.paid pe)
def s4_25 := job4.block.steps[25]'(by decide +kernel)
theorem s4_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_25 :=
  S8FlexTree.price_substep r job4 _ s4_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K24End29MixedD2.paid pe)
def s4_26 := job4.block.steps[26]'(by decide +kernel)
theorem s4_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_26 :=
  S8FlexTree.price_substep r job4 _ s4_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K24End29MixedD2.paid pe)
def s4_27 := job4.block.steps[27]'(by decide +kernel)
theorem s4_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_27 :=
  S8FlexTree.price_substep r job4 _ s4_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K24End29MixedD2.paid pe)
def s4_28 := job4.block.steps[28]'(by decide +kernel)
theorem s4_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_28 :=
  S8FlexTree.price_substep r job4 _ s4_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K24End29MixedD2.paid pe)
def s4_29 := job4.block.steps[29]'(by decide +kernel)
theorem s4_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_29 :=
  S8FlexTree.price_substep r job4 _ s4_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K24End29MixedD2.paid pe)
def s4_30 := job4.block.steps[30]'(by decide +kernel)
theorem s4_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_30 :=
  S8FlexTree.price_substep r job4 _ s4_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K30End35MixedD2.paid pe)
def s4_31 := job4.block.steps[31]'(by decide +kernel)
theorem s4_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_31 :=
  S8FlexTree.price_substep r job4 _ s4_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K30End35MixedD2.paid pe)
def s4_32 := job4.block.steps[32]'(by decide +kernel)
theorem s4_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_32 :=
  S8FlexTree.price_substep r job4 _ s4_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K30End35MixedD2.paid pe)
def s4_33 := job4.block.steps[33]'(by decide +kernel)
theorem s4_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_33 :=
  S8FlexTree.price_substep r job4 _ s4_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K30End35MixedD2.paid pe)
def s4_34 := job4.block.steps[34]'(by decide +kernel)
theorem s4_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_34 :=
  S8FlexTree.price_substep r job4 _ s4_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K30End35MixedD2.paid pe)
def s4_35 := job4.block.steps[35]'(by decide +kernel)
theorem s4_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_35 :=
  S8FlexTree.price_substep r job4 _ s4_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K30End35MixedD2.paid pe)
def s4_36 := job4.block.steps[36]'(by decide +kernel)
theorem s4_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_36 :=
  S8FlexTree.price_substep r job4 _ s4_36 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K36End41MixedD2.paid pe)
def s4_37 := job4.block.steps[37]'(by decide +kernel)
theorem s4_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_37 :=
  S8FlexTree.price_substep r job4 _ s4_37 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K36End41MixedD2.paid pe)
def s4_38 := job4.block.steps[38]'(by decide +kernel)
theorem s4_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_38 :=
  S8FlexTree.price_substep r job4 _ s4_38 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K36End41MixedD2.paid pe)
def s4_39 := job4.block.steps[39]'(by decide +kernel)
theorem s4_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_39 :=
  S8FlexTree.price_substep r job4 _ s4_39 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K36End41MixedD2.paid pe)
def s4_40 := job4.block.steps[40]'(by decide +kernel)
theorem s4_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_40 :=
  S8FlexTree.price_substep r job4 _ s4_40 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K36End41MixedD2.paid pe)
def s4_41 := job4.block.steps[41]'(by decide +kernel)
theorem s4_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_41 :=
  S8FlexTree.price_substep r job4 _ s4_41 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K36End41MixedD2.paid pe)
def s4_42 := job4.block.steps[42]'(by decide +kernel)
theorem s4_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_42 :=
  S8FlexTree.price_substep r job4 _ s4_42 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K42End47MixedD2.paid pe)
def s4_43 := job4.block.steps[43]'(by decide +kernel)
theorem s4_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_43 :=
  S8FlexTree.price_substep r job4 _ s4_43 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K42End47MixedD2.paid pe)
def s4_44 := job4.block.steps[44]'(by decide +kernel)
theorem s4_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_44 :=
  S8FlexTree.price_substep r job4 _ s4_44 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K42End47MixedD2.paid pe)
def s4_45 := job4.block.steps[45]'(by decide +kernel)
theorem s4_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_45 :=
  S8FlexTree.price_substep r job4 _ s4_45 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K42End47MixedD2.paid pe)
def s4_46 := job4.block.steps[46]'(by decide +kernel)
theorem s4_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_46 :=
  S8FlexTree.price_substep r job4 _ s4_46 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K42End47MixedD2.paid pe)
def s4_47 := job4.block.steps[47]'(by decide +kernel)
theorem s4_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_47 :=
  S8FlexTree.price_substep r job4 _ s4_47 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K42End47MixedD2.paid pe)
def s4_48 := job4.block.steps[48]'(by decide +kernel)
theorem s4_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_48 :=
  S8FlexTree.price_substep r job4 _ s4_48 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K48End53MixedD2.paid pe)
def s4_49 := job4.block.steps[49]'(by decide +kernel)
theorem s4_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_49 :=
  S8FlexTree.price_substep r job4 _ s4_49 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K48End53MixedD2.paid pe)
def s4_50 := job4.block.steps[50]'(by decide +kernel)
theorem s4_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_50 :=
  S8FlexTree.price_substep r job4 _ s4_50 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K48End53MixedD2.paid pe)
def s4_51 := job4.block.steps[51]'(by decide +kernel)
theorem s4_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_51 :=
  S8FlexTree.price_substep r job4 _ s4_51 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K48End53MixedD2.paid pe)
def s4_52 := job4.block.steps[52]'(by decide +kernel)
theorem s4_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_52 :=
  S8FlexTree.price_substep r job4 _ s4_52 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K48End53MixedD2.paid pe)
def s4_53 := job4.block.steps[53]'(by decide +kernel)
theorem s4_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_53 :=
  S8FlexTree.price_substep r job4 _ s4_53 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K48End53MixedD2.paid pe)
def s4_54 := job4.block.steps[54]'(by decide +kernel)
theorem s4_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_54 :=
  S8FlexTree.price_substep r job4 _ s4_54 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K54End59MixedD2.paid pe)
def s4_55 := job4.block.steps[55]'(by decide +kernel)
theorem s4_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_55 :=
  S8FlexTree.price_substep r job4 _ s4_55 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K54End59MixedD2.paid pe)
def s4_56 := job4.block.steps[56]'(by decide +kernel)
theorem s4_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_56 :=
  S8FlexTree.price_substep r job4 _ s4_56 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K54End59MixedD2.paid pe)
def s4_57 := job4.block.steps[57]'(by decide +kernel)
theorem s4_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_57 :=
  S8FlexTree.price_substep r job4 _ s4_57 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K54End59MixedD2.paid pe)
def s4_58 := job4.block.steps[58]'(by decide +kernel)
theorem s4_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_58 :=
  S8FlexTree.price_substep r job4 _ s4_58 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K54End59MixedD2.paid pe)
def s4_59 := job4.block.steps[59]'(by decide +kernel)
theorem s4_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_59 :=
  S8FlexTree.price_substep r job4 _ s4_59 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K54End59MixedD2.paid pe)
def s4_60 := job4.block.steps[60]'(by decide +kernel)
theorem s4_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_60 :=
  S8FlexTree.price_substep r job4 _ s4_60 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K60End61MixedD2.paid pe)
def s4_61 := job4.block.steps[61]'(by decide +kernel)
theorem s4_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_61 :=
  S8FlexTree.price_substep r job4 _ s4_61 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J4K60End61MixedD2.paid pe)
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
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K0End5MixedD2.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K0End5MixedD2.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K0End5MixedD2.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K0End5MixedD2.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K0End5MixedD2.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K0End5MixedD2.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K6End11MixedD2.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K6End11MixedD2.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K6End11MixedD2.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K6End11MixedD2.paid pe)
def s5_10 := job5.block.steps[10]'(by decide +kernel)
theorem s5_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_10 :=
  S8FlexTree.price_substep r job5 _ s5_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K6End11MixedD2.paid pe)
def s5_11 := job5.block.steps[11]'(by decide +kernel)
theorem s5_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_11 :=
  S8FlexTree.price_substep r job5 _ s5_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K6End11MixedD2.paid pe)
def s5_12 := job5.block.steps[12]'(by decide +kernel)
theorem s5_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_12 :=
  S8FlexTree.price_substep r job5 _ s5_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K12End17MixedD2.paid pe)
def s5_13 := job5.block.steps[13]'(by decide +kernel)
theorem s5_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_13 :=
  S8FlexTree.price_substep r job5 _ s5_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K12End17MixedD2.paid pe)
def s5_14 := job5.block.steps[14]'(by decide +kernel)
theorem s5_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_14 :=
  S8FlexTree.price_substep r job5 _ s5_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K12End17MixedD2.paid pe)
def s5_15 := job5.block.steps[15]'(by decide +kernel)
theorem s5_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_15 :=
  S8FlexTree.price_substep r job5 _ s5_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K12End17MixedD2.paid pe)
def s5_16 := job5.block.steps[16]'(by decide +kernel)
theorem s5_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_16 :=
  S8FlexTree.price_substep r job5 _ s5_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K12End17MixedD2.paid pe)
def s5_17 := job5.block.steps[17]'(by decide +kernel)
theorem s5_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_17 :=
  S8FlexTree.price_substep r job5 _ s5_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K12End17MixedD2.paid pe)
def s5_18 := job5.block.steps[18]'(by decide +kernel)
theorem s5_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_18 :=
  S8FlexTree.price_substep r job5 _ s5_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K18End23MixedD2.paid pe)
def s5_19 := job5.block.steps[19]'(by decide +kernel)
theorem s5_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_19 :=
  S8FlexTree.price_substep r job5 _ s5_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K18End23MixedD2.paid pe)
def s5_20 := job5.block.steps[20]'(by decide +kernel)
theorem s5_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_20 :=
  S8FlexTree.price_substep r job5 _ s5_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K18End23MixedD2.paid pe)
def s5_21 := job5.block.steps[21]'(by decide +kernel)
theorem s5_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_21 :=
  S8FlexTree.price_substep r job5 _ s5_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K18End23MixedD2.paid pe)
def s5_22 := job5.block.steps[22]'(by decide +kernel)
theorem s5_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_22 :=
  S8FlexTree.price_substep r job5 _ s5_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K18End23MixedD2.paid pe)
def s5_23 := job5.block.steps[23]'(by decide +kernel)
theorem s5_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_23 :=
  S8FlexTree.price_substep r job5 _ s5_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K18End23MixedD2.paid pe)
def s5_24 := job5.block.steps[24]'(by decide +kernel)
theorem s5_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_24 :=
  S8FlexTree.price_substep r job5 _ s5_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K24End29MixedD2.paid pe)
def s5_25 := job5.block.steps[25]'(by decide +kernel)
theorem s5_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_25 :=
  S8FlexTree.price_substep r job5 _ s5_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K24End29MixedD2.paid pe)
def s5_26 := job5.block.steps[26]'(by decide +kernel)
theorem s5_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_26 :=
  S8FlexTree.price_substep r job5 _ s5_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K24End29MixedD2.paid pe)
def s5_27 := job5.block.steps[27]'(by decide +kernel)
theorem s5_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_27 :=
  S8FlexTree.price_substep r job5 _ s5_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K24End29MixedD2.paid pe)
def s5_28 := job5.block.steps[28]'(by decide +kernel)
theorem s5_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_28 :=
  S8FlexTree.price_substep r job5 _ s5_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K24End29MixedD2.paid pe)
def s5_29 := job5.block.steps[29]'(by decide +kernel)
theorem s5_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_29 :=
  S8FlexTree.price_substep r job5 _ s5_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K24End29MixedD2.paid pe)
def s5_30 := job5.block.steps[30]'(by decide +kernel)
theorem s5_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_30 :=
  S8FlexTree.price_substep r job5 _ s5_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K30End35MixedD2.paid pe)
def s5_31 := job5.block.steps[31]'(by decide +kernel)
theorem s5_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_31 :=
  S8FlexTree.price_substep r job5 _ s5_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K30End35MixedD2.paid pe)
def s5_32 := job5.block.steps[32]'(by decide +kernel)
theorem s5_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_32 :=
  S8FlexTree.price_substep r job5 _ s5_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K30End35MixedD2.paid pe)
def s5_33 := job5.block.steps[33]'(by decide +kernel)
theorem s5_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_33 :=
  S8FlexTree.price_substep r job5 _ s5_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K30End35MixedD2.paid pe)
def s5_34 := job5.block.steps[34]'(by decide +kernel)
theorem s5_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_34 :=
  S8FlexTree.price_substep r job5 _ s5_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K30End35MixedD2.paid pe)
def s5_35 := job5.block.steps[35]'(by decide +kernel)
theorem s5_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_35 :=
  S8FlexTree.price_substep r job5 _ s5_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K30End35MixedD2.paid pe)
def s5_36 := job5.block.steps[36]'(by decide +kernel)
theorem s5_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_36 :=
  S8FlexTree.price_substep r job5 _ s5_36 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K36End41MixedD2.paid pe)
def s5_37 := job5.block.steps[37]'(by decide +kernel)
theorem s5_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_37 :=
  S8FlexTree.price_substep r job5 _ s5_37 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K36End41MixedD2.paid pe)
def s5_38 := job5.block.steps[38]'(by decide +kernel)
theorem s5_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_38 :=
  S8FlexTree.price_substep r job5 _ s5_38 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K36End41MixedD2.paid pe)
def s5_39 := job5.block.steps[39]'(by decide +kernel)
theorem s5_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_39 :=
  S8FlexTree.price_substep r job5 _ s5_39 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K36End41MixedD2.paid pe)
def s5_40 := job5.block.steps[40]'(by decide +kernel)
theorem s5_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_40 :=
  S8FlexTree.price_substep r job5 _ s5_40 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K36End41MixedD2.paid pe)
def s5_41 := job5.block.steps[41]'(by decide +kernel)
theorem s5_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_41 :=
  S8FlexTree.price_substep r job5 _ s5_41 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J5K36End41MixedD2.paid pe)
def s5_42 := job5.block.steps[42]'(by decide +kernel)
/-- plan block 5 (absolute), plan cells all; engine pair fee 0.101758506, Lean charge ≤ 0.101758506. -/
def b005_0 : PairBlock :=
  ⟨.square (138460248833333333333333572823/384996352000000000000000665600) (334434793306169941/1000000000000000000) (741045994691148893/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(193/800), (121128813103/500000000000), (2000000000000589/2000000000000000), (21/50), (47803/200000), (166390902243083841/125000000000000000), (36365918972053/500000000000000000), 4, 2599119890507, (81678535010438857/500000000000000000), 20, [((51063/200000), (566643367089517/10000000000000000)), ((56689/200000), (32236872120051391/200000000000000000)), ((12463/40000), (15987896218334137/62500000000000000))]⟩,
   (193/800), 700, (12719813306208781/125000000000000000)⟩

theorem b005_0_check : b005_0.check r 232 = true := by decide +kernel

def b005_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (798541904485877312313/2000000000000000000000), (21/50), (125000000000036812403986477901/125000000000000000000000000000), (66599644055235750336642450483/50000000000000000000000000000), (118648254749887785849839/200000000000000000000000000000)⟩
theorem b005_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((334434793306169941/1000000000000000000):ℚ):ℝ)*ℓ + (((741045994691148893/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((138460248833333333333333572823/384996352000000000000000665600):ℚ)*ℓ)) (Real.exp (((193/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (138460248833333333333333572823/384996352000000000000000665600) (193/800) (598/5) b005_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (138460248833333333333333572823/384996352000000000000000665600) (193/800) (598/5) b005_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((334434793306169941/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (138460248833333333333333572823/384996352000000000000000665600) (193/800) (598/5) b005_0_w := by decide +kernel
  have ed : ((741045994691148893/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (138460248833333333333333572823/384996352000000000000000665600) (193/800) (598/5) b005_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s5_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_42 :=
  LocalHeight.absolute pe context job5 s5_42 b005_0 (138460248833333333333333572823/384996352000000000000000665600) (250073457718673987/250000000000000000) ⟨(334434793306169941/1000000000000000000),(741045994691148893/1000000000000000000),(46176480189146371/1000000000000000000),(587237998289716691/200000000000000000),(1678231597088627/500000000000000000)⟩ ⟨(138460248833333333333333572823/384996352000000000000000665600),0,(247911994840464931/500000000000000000),(1000000),(5)⟩
    b005_0_check rfl (b005_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s5_43 := job5.block.steps[43]'(by decide +kernel)
theorem s5_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_43 :=
  LocalHeight.absolute pe context job5 s5_43 b005_0 (138460248833333333333333572823/384996352000000000000000665600) (250073457718673987/250000000000000000) ⟨(334434793306169941/1000000000000000000),(741045994691148893/1000000000000000000),(9391517211974309/200000000000000000),(587237998289716691/200000000000000000),(1706620000612517/500000000000000000)⟩ ⟨(138460248833333333333333572823/384996352000000000000000665600),0,(500000000000000009/1000000000000000000),(1000000),(5)⟩
    b005_0_check rfl (b005_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
  S8FlexTree.price_substep r job6 _ s6_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K0End5MixedD2.paid pe)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K0End5MixedD2.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K0End5MixedD2.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K0End5MixedD2.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K0End5MixedD2.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K0End5MixedD2.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K6End11MixedD2.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K6End11MixedD2.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K6End11MixedD2.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K6End11MixedD2.paid pe)
def s6_10 := job6.block.steps[10]'(by decide +kernel)
theorem s6_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_10 :=
  S8FlexTree.price_substep r job6 _ s6_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K6End11MixedD2.paid pe)
def s6_11 := job6.block.steps[11]'(by decide +kernel)
theorem s6_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_11 :=
  S8FlexTree.price_substep r job6 _ s6_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K6End11MixedD2.paid pe)
def s6_12 := job6.block.steps[12]'(by decide +kernel)
theorem s6_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_12 :=
  S8FlexTree.price_substep r job6 _ s6_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K12End17MixedD2.paid pe)
def s6_13 := job6.block.steps[13]'(by decide +kernel)
theorem s6_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_13 :=
  S8FlexTree.price_substep r job6 _ s6_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K12End17MixedD2.paid pe)
def s6_14 := job6.block.steps[14]'(by decide +kernel)
theorem s6_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_14 :=
  S8FlexTree.price_substep r job6 _ s6_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K12End17MixedD2.paid pe)
def s6_15 := job6.block.steps[15]'(by decide +kernel)
theorem s6_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_15 :=
  S8FlexTree.price_substep r job6 _ s6_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K12End17MixedD2.paid pe)
def s6_16 := job6.block.steps[16]'(by decide +kernel)
theorem s6_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_16 :=
  S8FlexTree.price_substep r job6 _ s6_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K12End17MixedD2.paid pe)
def s6_17 := job6.block.steps[17]'(by decide +kernel)
theorem s6_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_17 :=
  S8FlexTree.price_substep r job6 _ s6_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K12End17MixedD2.paid pe)
def s6_18 := job6.block.steps[18]'(by decide +kernel)
theorem s6_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_18 :=
  S8FlexTree.price_substep r job6 _ s6_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K18End23MixedD2.paid pe)
def s6_19 := job6.block.steps[19]'(by decide +kernel)
theorem s6_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_19 :=
  S8FlexTree.price_substep r job6 _ s6_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K18End23MixedD2.paid pe)
def s6_20 := job6.block.steps[20]'(by decide +kernel)
theorem s6_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_20 :=
  S8FlexTree.price_substep r job6 _ s6_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K18End23MixedD2.paid pe)
def s6_21 := job6.block.steps[21]'(by decide +kernel)
theorem s6_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_21 :=
  S8FlexTree.price_substep r job6 _ s6_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K18End23MixedD2.paid pe)
def s6_22 := job6.block.steps[22]'(by decide +kernel)
theorem s6_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_22 :=
  S8FlexTree.price_substep r job6 _ s6_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K18End23MixedD2.paid pe)
def s6_23 := job6.block.steps[23]'(by decide +kernel)
theorem s6_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_23 :=
  S8FlexTree.price_substep r job6 _ s6_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K18End23MixedD2.paid pe)
def s6_24 := job6.block.steps[24]'(by decide +kernel)
theorem s6_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_24 :=
  S8FlexTree.price_substep r job6 _ s6_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K24End29MixedD2.paid pe)
def s6_25 := job6.block.steps[25]'(by decide +kernel)
theorem s6_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_25 :=
  S8FlexTree.price_substep r job6 _ s6_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K24End29MixedD2.paid pe)
def s6_26 := job6.block.steps[26]'(by decide +kernel)
theorem s6_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_26 :=
  S8FlexTree.price_substep r job6 _ s6_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K24End29MixedD2.paid pe)
def s6_27 := job6.block.steps[27]'(by decide +kernel)
theorem s6_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_27 :=
  S8FlexTree.price_substep r job6 _ s6_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K24End29MixedD2.paid pe)
def s6_28 := job6.block.steps[28]'(by decide +kernel)
theorem s6_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_28 :=
  S8FlexTree.price_substep r job6 _ s6_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K24End29MixedD2.paid pe)
def s6_29 := job6.block.steps[29]'(by decide +kernel)
theorem s6_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_29 :=
  S8FlexTree.price_substep r job6 _ s6_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K24End29MixedD2.paid pe)
def s6_30 := job6.block.steps[30]'(by decide +kernel)
theorem s6_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_30 :=
  S8FlexTree.price_substep r job6 _ s6_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K30End34MixedD2.paid pe)
def s6_31 := job6.block.steps[31]'(by decide +kernel)
theorem s6_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_31 :=
  S8FlexTree.price_substep r job6 _ s6_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K30End34MixedD2.paid pe)
def s6_32 := job6.block.steps[32]'(by decide +kernel)
theorem s6_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_32 :=
  S8FlexTree.price_substep r job6 _ s6_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K30End34MixedD2.paid pe)
def s6_33 := job6.block.steps[33]'(by decide +kernel)
theorem s6_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_33 :=
  S8FlexTree.price_substep r job6 _ s6_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K30End34MixedD2.paid pe)
def s6_34 := job6.block.steps[34]'(by decide +kernel)
theorem s6_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_34 :=
  S8FlexTree.price_substep r job6 _ s6_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J6K30End34MixedD2.paid pe)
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
  S8FlexTree.price_substep r job7 _ s7_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K0End5MixedD2.paid pe)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K0End5MixedD2.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K0End5MixedD2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K0End5MixedD2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K0End5MixedD2.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K0End5MixedD2.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K6End11MixedD2.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K6End11MixedD2.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K6End11MixedD2.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K6End11MixedD2.paid pe)
def s7_10 := job7.block.steps[10]'(by decide +kernel)
theorem s7_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_10 :=
  S8FlexTree.price_substep r job7 _ s7_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K6End11MixedD2.paid pe)
def s7_11 := job7.block.steps[11]'(by decide +kernel)
theorem s7_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_11 :=
  S8FlexTree.price_substep r job7 _ s7_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K6End11MixedD2.paid pe)
def s7_12 := job7.block.steps[12]'(by decide +kernel)
theorem s7_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_12 :=
  S8FlexTree.price_substep r job7 _ s7_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K12End17MixedD2.paid pe)
def s7_13 := job7.block.steps[13]'(by decide +kernel)
theorem s7_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_13 :=
  S8FlexTree.price_substep r job7 _ s7_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K12End17MixedD2.paid pe)
def s7_14 := job7.block.steps[14]'(by decide +kernel)
theorem s7_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_14 :=
  S8FlexTree.price_substep r job7 _ s7_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K12End17MixedD2.paid pe)
def s7_15 := job7.block.steps[15]'(by decide +kernel)
theorem s7_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_15 :=
  S8FlexTree.price_substep r job7 _ s7_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K12End17MixedD2.paid pe)
def s7_16 := job7.block.steps[16]'(by decide +kernel)
theorem s7_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_16 :=
  S8FlexTree.price_substep r job7 _ s7_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K12End17MixedD2.paid pe)
def s7_17 := job7.block.steps[17]'(by decide +kernel)
theorem s7_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_17 :=
  S8FlexTree.price_substep r job7 _ s7_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K12End17MixedD2.paid pe)
def s7_18 := job7.block.steps[18]'(by decide +kernel)
theorem s7_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_18 :=
  S8FlexTree.price_substep r job7 _ s7_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K18End23MixedD2.paid pe)
def s7_19 := job7.block.steps[19]'(by decide +kernel)
theorem s7_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_19 :=
  S8FlexTree.price_substep r job7 _ s7_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K18End23MixedD2.paid pe)
def s7_20 := job7.block.steps[20]'(by decide +kernel)
theorem s7_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_20 :=
  S8FlexTree.price_substep r job7 _ s7_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K18End23MixedD2.paid pe)
def s7_21 := job7.block.steps[21]'(by decide +kernel)
theorem s7_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_21 :=
  S8FlexTree.price_substep r job7 _ s7_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K18End23MixedD2.paid pe)
def s7_22 := job7.block.steps[22]'(by decide +kernel)
theorem s7_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_22 :=
  S8FlexTree.price_substep r job7 _ s7_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K18End23MixedD2.paid pe)
def s7_23 := job7.block.steps[23]'(by decide +kernel)
theorem s7_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_23 :=
  S8FlexTree.price_substep r job7 _ s7_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K18End23MixedD2.paid pe)
def s7_24 := job7.block.steps[24]'(by decide +kernel)
theorem s7_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_24 :=
  S8FlexTree.price_substep r job7 _ s7_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K24End29MixedD2.paid pe)
def s7_25 := job7.block.steps[25]'(by decide +kernel)
theorem s7_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_25 :=
  S8FlexTree.price_substep r job7 _ s7_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K24End29MixedD2.paid pe)
def s7_26 := job7.block.steps[26]'(by decide +kernel)
theorem s7_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_26 :=
  S8FlexTree.price_substep r job7 _ s7_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K24End29MixedD2.paid pe)
def s7_27 := job7.block.steps[27]'(by decide +kernel)
theorem s7_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_27 :=
  S8FlexTree.price_substep r job7 _ s7_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K24End29MixedD2.paid pe)
def s7_28 := job7.block.steps[28]'(by decide +kernel)
theorem s7_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_28 :=
  S8FlexTree.price_substep r job7 _ s7_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K24End29MixedD2.paid pe)
def s7_29 := job7.block.steps[29]'(by decide +kernel)
theorem s7_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_29 :=
  S8FlexTree.price_substep r job7 _ s7_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K24End29MixedD2.paid pe)
def s7_30 := job7.block.steps[30]'(by decide +kernel)
theorem s7_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_30 :=
  S8FlexTree.price_substep r job7 _ s7_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K30End35MixedD2.paid pe)
def s7_31 := job7.block.steps[31]'(by decide +kernel)
theorem s7_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_31 :=
  S8FlexTree.price_substep r job7 _ s7_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K30End35MixedD2.paid pe)
def s7_32 := job7.block.steps[32]'(by decide +kernel)
theorem s7_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_32 :=
  S8FlexTree.price_substep r job7 _ s7_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K30End35MixedD2.paid pe)
def s7_33 := job7.block.steps[33]'(by decide +kernel)
theorem s7_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_33 :=
  S8FlexTree.price_substep r job7 _ s7_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K30End35MixedD2.paid pe)
def s7_34 := job7.block.steps[34]'(by decide +kernel)
theorem s7_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_34 :=
  S8FlexTree.price_substep r job7 _ s7_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K30End35MixedD2.paid pe)
def s7_35 := job7.block.steps[35]'(by decide +kernel)
theorem s7_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_35 :=
  S8FlexTree.price_substep r job7 _ s7_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J7K30End35MixedD2.paid pe)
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
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K0End5MixedD2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K0End5MixedD2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K0End5MixedD2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K0End5MixedD2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K0End5MixedD2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K0End5MixedD2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K6End11MixedD2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K6End11MixedD2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K6End11MixedD2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K6End11MixedD2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K6End11MixedD2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K6End11MixedD2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K12End17MixedD2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K12End17MixedD2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K12End17MixedD2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K12End17MixedD2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K12End17MixedD2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K12End17MixedD2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K18End23MixedD2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K18End23MixedD2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K18End23MixedD2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K18End23MixedD2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K18End23MixedD2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K18End23MixedD2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K24End29MixedD2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K24End29MixedD2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K24End29MixedD2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K24End29MixedD2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K24End29MixedD2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K24End29MixedD2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K30End34MixedD2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K30End34MixedD2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K30End34MixedD2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K30End34MixedD2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  S8FlexTree.price_substep r job8 _ s8_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J8K30End34MixedD2.paid pe)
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
end ClosedCusp.Medium293Row230.Point0

namespace ClosedCusp.Medium293Row230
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
end ClosedCusp.Medium293Row230

namespace ClosedCusp.Medium293Row230.Point8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s9_0 := job9.block.steps[0]'(by decide +kernel)
theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K0End5MixedD2.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K0End5MixedD2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K0End5MixedD2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K0End5MixedD2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K0End5MixedD2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K0End5MixedD2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K6End11MixedD2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K6End11MixedD2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K6End11MixedD2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K6End11MixedD2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K6End11MixedD2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K6End11MixedD2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K12End17MixedD2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K12End17MixedD2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K12End17MixedD2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K12End17MixedD2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K12End17MixedD2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K12End17MixedD2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K18End23MixedD2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K18End23MixedD2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K18End23MixedD2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K18End23MixedD2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K18End23MixedD2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K18End23MixedD2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K24End29MixedD2.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K24End29MixedD2.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K24End29MixedD2.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K24End29MixedD2.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K24End29MixedD2.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K24End29MixedD2.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  S8FlexTree.price_substep r job9 _ s9_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K30End35MixedD2.paid pe)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  S8FlexTree.price_substep r job9 _ s9_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K30End35MixedD2.paid pe)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  S8FlexTree.price_substep r job9 _ s9_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K30End35MixedD2.paid pe)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  S8FlexTree.price_substep r job9 _ s9_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K30End35MixedD2.paid pe)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  S8FlexTree.price_substep r job9 _ s9_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K30End35MixedD2.paid pe)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  S8FlexTree.price_substep r job9 _ s9_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K30End35MixedD2.paid pe)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  S8FlexTree.price_substep r job9 _ s9_36 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K36End41MixedD2.paid pe)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  S8FlexTree.price_substep r job9 _ s9_37 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K36End41MixedD2.paid pe)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  S8FlexTree.price_substep r job9 _ s9_38 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K36End41MixedD2.paid pe)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  S8FlexTree.price_substep r job9 _ s9_39 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K36End41MixedD2.paid pe)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  S8FlexTree.price_substep r job9 _ s9_40 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K36End41MixedD2.paid pe)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  S8FlexTree.price_substep r job9 _ s9_41 context.adm context.deg (by decide +kernel) (PackedActualCoupon230J9K36End41MixedD2.paid pe)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0288705452, Lean charge ≤ 0.0288705452. -/
def b009_0 : PairBlock :=
  ⟨.square (65179991633333333333333446139/192498176000000000000000332800) (33419423535732827/100000000000000000) (271655445993788141/250000000000000000) (250073457718673987/250000000000000000),
   ⟨(459/1600), (9005733763/31250000000), (1000000000000001257/1000000000000000000), (21/50), (193239/1000000), (2590989561313047/1953125000000000), (3524312895651/7812500000000000), 4, 10892980196, (32671415791441807/200000000000000000), 20, [((289509/1000000), (9139803797918561/1000000000000000000)), ((36847/125000), (1086766602404803/40000000000000000)), ((75011/250000), (2805159359597193/62500000000000000))]⟩,
   (459/1600), 700, (28870545171313441/1000000000000000000)⟩

theorem b009_0_check : b009_0.check r 232 = true := by decide +kernel

def b009_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1657745648561119674781/10000000000000000000000), (21/50), (200000000000000251349339282211/200000000000000000000000000000), (332995882497090929461456208721/250000000000000000000000000000), (1372500969690179514597093/1000000000000000000000000000000)⟩
theorem b009_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((33419423535732827/100000000000000000):ℚ):ℝ)*ℓ + (((271655445993788141/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((65179991633333333333333446139/192498176000000000000000332800):ℚ)*ℓ)) (Real.exp (((459/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (598/5) b009_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (598/5) b009_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((33419423535732827/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (598/5) b009_0_w := by decide +kernel
  have ed : ((271655445993788141/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (598/5) b009_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  LocalHeight.absolute pe context job9 s9_42 b009_0 (65179991633333333333333446139/192498176000000000000000332800) (250073457718673987/250000000000000000) ⟨(33419423535732827/100000000000000000),(271655445993788141/250000000000000000),(21721372917848523/200000000000000000),(291374120791531889/100000000000000000),(777302378858187/100000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(190101598837223301/250000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  LocalHeight.absolute pe context job9 s9_43 b009_0 (65179991633333333333333446139/192498176000000000000000332800) (250073457718673987/250000000000000000) ⟨(33419423535732827/100000000000000000),(271655445993788141/250000000000000000),(58556226815861703/500000000000000000),(291374120791531889/100000000000000000),(1676354236836597/200000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(24675654709616923/31250000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_44 := job9.block.steps[44]'(by decide +kernel)
theorem s9_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_44 :=
  LocalHeight.absolute pe context job9 s9_44 b009_0 (65179991633333333333333446139/192498176000000000000000332800) (250073457718673987/250000000000000000) ⟨(33419423535732827/100000000000000000),(271655445993788141/250000000000000000),(118776641832128671/1000000000000000000),(291374120791531889/100000000000000000),(1062609700110581/125000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0302237624, Lean charge ≤ 0.0302237624. -/
def b010_1 : PairBlock :=
  ⟨.square (2823/8320) (335015024609260691/1000000000000000000) (272572750644888873/250000000000000000) (250073457718673987/250000000000000000),
   ⟨(57636696083/200000000000), (93/320), (40000000000000043/40000000000000000), (21/50), (47841/250000), (331541625050330907/250000000000000000), (486124983223031/1000000000000000000), 4, 8704747470, (163357081213112773/1000000000000000000), 20, [((72599/250000), (1529629338639377/200000000000000000)), ((14741/50000), (4553527712246987/200000000000000000)), ((59849/200000), (9416318450709189/250000000000000000))]⟩,
   (27737397166666666666666714501/96249088000000000000000166400), 700, (7555940597209083/250000000000000000)⟩

theorem b010_1_check : b010_1.check r 232 = true := by decide +kernel

def b010_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1632958113604196486371/10000000000000000000000), (21/50), (250000000000000268672470259707/250000000000000000000000000000), (20812249761514943921476670889/15625000000000000000000000000), (83412828352026174443037/62500000000000000000000000000)⟩
theorem b010_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335015024609260691/1000000000000000000):ℚ):ℝ)*ℓ + (((272572750644888873/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2823/8320):ℚ)*ℓ)) (Real.exp (((27737397166666666666666714501/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335015024609260691/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_1_w := by decide +kernel
  have ed : ((272572750644888873/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  LocalHeight.absolute pe context job10 s10_0 b010_1 (2823/8320) (250073457718673987/250000000000000000) ⟨(335015024609260691/1000000000000000000),(272572750644888873/250000000000000000),(177229370117733251/1000000000000000000),(1453266230825189801/500000000000000000),(1577708095060719/125000000000000000)⟩ ⟨(2823/8320),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b010_1_check rfl (b010_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  LocalHeight.absolute pe context job10 s10_1 b010_1 (2823/8320) (250073457718673987/250000000000000000) ⟨(335015024609260691/1000000000000000000),(272572750644888873/250000000000000000),(1194432234359223/6250000000000000),(1453266230825189801/500000000000000000),(13610135368588427/1000000000000000000)⟩ ⟨(2823/8320),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b010_1_check rfl (b010_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0269940422, Lean charge ≤ 0.0269940422. -/
def b010_2 : PairBlock :=
  ⟨.square (2807/8320) (333400537753990537/1000000000000000000) (1098701827248988111/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(57636696083/200000000000), (93/320), (40000000000000043/40000000000000000), (21/50), (47841/250000), (331541625050330907/250000000000000000), (486124983223031/1000000000000000000), 4, 8704747470, (163357081213112773/1000000000000000000), 20, [((72599/250000), (1529629338639377/200000000000000000)), ((14741/50000), (4553527712246987/200000000000000000)), ((59849/200000), (9416318450709189/250000000000000000))]⟩,
   (27737397166666666666666714501/96249088000000000000000166400), 700, (26994042230822801/1000000000000000000)⟩

theorem b010_2_check : b010_2.check r 232 = true := by decide +kernel

def b010_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (31522391893762021367/200000000000000000000), (21/50), (250000000000000268672470259707/250000000000000000000000000000), (332995677151701724792035702303/250000000000000000000000000000), (1440949432758402654765899/1000000000000000000000000000000)⟩
theorem b010_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((333400537753990537/1000000000000000000):ℚ):ℝ)*ℓ + (((1098701827248988111/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2807/8320):ℚ)*ℓ)) (Real.exp (((27737397166666666666666714501/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((333400537753990537/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_2_w := by decide +kernel
  have ed : ((1098701827248988111/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (598/5) b010_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  LocalHeight.absolute pe context job10 s10_2 b010_2 (2807/8320) (250073457718673987/250000000000000000) ⟨(333400537753990537/1000000000000000000),(1098701827248988111/1000000000000000000),(81470807836047487/1000000000000000000),(1459820708635653997/500000000000000000),(2927245980319317/500000000000000000)⟩ ⟨(2807/8320),0,(8232431904992631/12500000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  LocalHeight.absolute pe context job10 s10_3 b010_2 (2807/8320) (250073457718673987/250000000000000000) ⟨(333400537753990537/1000000000000000000),(1098701827248988111/1000000000000000000),(2745350812171179/31250000000000000),(1459820708635653997/500000000000000000),(6312988786396663/1000000000000000000)⟩ ⟨(2807/8320),0,(136779506268606487/200000000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  LocalHeight.absolute pe context job10 s10_4 b010_2 (2807/8320) (250073457718673987/250000000000000000) ⟨(333400537753990537/1000000000000000000),(1098701827248988111/1000000000000000000),(94731329083979707/1000000000000000000),(1459820708635653997/500000000000000000),(680739297023863/100000000000000000)⟩ ⟨(2807/8320),0,(710172642140901943/1000000000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  LocalHeight.absolute pe context job10 s10_5 b010_2 (2807/8320) (250073457718673987/250000000000000000) ⟨(333400537753990537/1000000000000000000),(1098701827248988111/1000000000000000000),(51075125070491971/500000000000000000),(1459820708635653997/500000000000000000),(917564576368127/125000000000000000)⟩ ⟨(2807/8320),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  LocalHeight.absolute pe context job10 s10_6 b010_2 (2807/8320) (250073457718673987/250000000000000000) ⟨(333400537753990537/1000000000000000000),(1098701827248988111/1000000000000000000),(11015018689978697/100000000000000000),(1459820708635653997/500000000000000000),(316615681516449/40000000000000000)⟩ ⟨(2807/8320),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  LocalHeight.absolute pe context job10 s10_7 b010_2 (2807/8320) (250073457718673987/250000000000000000) ⟨(333400537753990537/1000000000000000000),(1098701827248988111/1000000000000000000),(118776641832128671/1000000000000000000),(1459820708635653997/500000000000000000),(8535289058594261/1000000000000000000)⟩ ⟨(2807/8320),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0277445726, Lean charge ≤ 0.0277445726. -/
def b010_3 : PairBlock :=
  ⟨.square (14063/41600) (83594330912448053/250000000000000000) (1108238880498645211/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(93/320), (469/1600), (1000000000000000803/1000000000000000000), (21/50), (94447/500000), (8284767736064523/6250000000000000), (13410754645159/25000000000000000), 4, 6478289847, (163357085072584201/1000000000000000000), 20, [((146111/500000), (5480011037408161/1000000000000000000)), ((36927/125000), (408768903362113/25000000000000000)), ((29861/100000), (5420919564184751/200000000000000000))]⟩,
   (93/320), 700, (27744572575796429/1000000000000000000)⟩

theorem b010_3_check : b010_3.check r 232 = true := by decide +kernel

def b010_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (151168570261409361787/1000000000000000000000), (21/50), (500000000000000401269990327059/500000000000000000000000000000), (332995791605672861628051695343/250000000000000000000000000000), (1402798109046123982768219/1000000000000000000000000000000)⟩
theorem b010_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83594330912448053/250000000000000000):ℚ):ℝ)*ℓ + (((1108238880498645211/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14063/41600):ℚ)*ℓ)) (Real.exp (((93/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14063/41600) (93/320) (598/5) b010_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14063/41600) (93/320) (598/5) b010_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83594330912448053/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14063/41600) (93/320) (598/5) b010_3_w := by decide +kernel
  have ed : ((1108238880498645211/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14063/41600) (93/320) (598/5) b010_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  LocalHeight.absolute pe context job10 s10_8 b010_3 (14063/41600) (250073457718673987/250000000000000000) ⟨(83594330912448053/250000000000000000),(1108238880498645211/1000000000000000000),(177229370117733251/1000000000000000000),(2910668776134432129/1000000000000000000),(12657510821080109/1000000000000000000)⟩ ⟨(14063/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b010_3_check rfl (b010_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  LocalHeight.absolute pe context job10 s10_9 b010_3 (14063/41600) (250073457718673987/250000000000000000) ⟨(83594330912448053/250000000000000000),(1108238880498645211/1000000000000000000),(1194432234359223/6250000000000000),(2910668776134432129/1000000000000000000),(13648788727426413/1000000000000000000)⟩ ⟨(14063/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b010_3_check rfl (b010_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0245929222, Lean charge ≤ 0.0245929222. -/
def b010_4 : PairBlock :=
  ⟨.square (13983/41600) (33273949445621249/100000000000000000) (1116680833830985997/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(93/320), (469/1600), (1000000000000000803/1000000000000000000), (21/50), (94447/500000), (8284767736064523/6250000000000000), (13410754645159/25000000000000000), 4, 6478289847, (163357085072584201/1000000000000000000), 20, [((146111/500000), (5480011037408161/1000000000000000000)), ((36927/125000), (408768903362113/25000000000000000)), ((29861/100000), (5420919564184751/200000000000000000))]⟩,
   (93/320), 700, (12296461101202361/500000000000000000)⟩

theorem b010_4_check : b010_4.check r 232 = true := by decide +kernel

def b010_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (363659103580030696971/2500000000000000000000), (21/50), (500000000000000401269990327059/500000000000000000000000000000), (10406108008496285488881440031/7812500000000000000000000000), (47330501238170372853323/31250000000000000000000000000)⟩
theorem b010_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((33273949445621249/100000000000000000):ℚ):ℝ)*ℓ + (((1116680833830985997/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13983/41600):ℚ)*ℓ)) (Real.exp (((93/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13983/41600) (93/320) (598/5) b010_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13983/41600) (93/320) (598/5) b010_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((33273949445621249/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13983/41600) (93/320) (598/5) b010_4_w := by decide +kernel
  have ed : ((1116680833830985997/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13983/41600) (93/320) (598/5) b010_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  LocalHeight.absolute pe context job10 s10_10 b010_4 (13983/41600) (250073457718673987/250000000000000000) ⟨(33273949445621249/100000000000000000),(1116680833830985997/1000000000000000000),(81470807836047487/1000000000000000000),(1462006253842477191/500000000000000000),(117439728588797/20000000000000000)⟩ ⟨(13983/41600),0,(8232431904992631/12500000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  LocalHeight.absolute pe context job10 s10_11 b010_4 (13983/41600) (250073457718673987/250000000000000000) ⟨(33273949445621249/100000000000000000),(1116680833830985997/1000000000000000000),(2745350812171179/31250000000000000),(1462006253842477191/500000000000000000),(6331853341358661/1000000000000000000)⟩ ⟨(13983/41600),0,(136779506268606487/200000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  LocalHeight.absolute pe context job10 s10_12 b010_4 (13983/41600) (250073457718673987/250000000000000000) ⟨(33273949445621249/100000000000000000),(1116680833830985997/1000000000000000000),(94731329083979707/1000000000000000000),(1462006253842477191/500000000000000000),(1365546982038901/200000000000000000)⟩ ⟨(13983/41600),0,(710172642140901943/1000000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  LocalHeight.absolute pe context job10 s10_13 b010_4 (13983/41600) (250073457718673987/250000000000000000) ⟨(33273949445621249/100000000000000000),(1116680833830985997/1000000000000000000),(51075125070491971/500000000000000000),(1462006253842477191/500000000000000000),(1472490327575581/200000000000000000)⟩ ⟨(13983/41600),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  LocalHeight.absolute pe context job10 s10_14 b010_4 (13983/41600) (250073457718673987/250000000000000000) ⟨(33273949445621249/100000000000000000),(1116680833830985997/1000000000000000000),(11015018689978697/100000000000000000),(1462006253842477191/500000000000000000),(1984761228762573/250000000000000000)⟩ ⟨(13983/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  LocalHeight.absolute pe context job10 s10_15 b010_4 (13983/41600) (250073457718673987/250000000000000000) ⟨(33273949445621249/100000000000000000),(1116680833830985997/1000000000000000000),(118776641832128671/1000000000000000000),(1462006253842477191/500000000000000000),(1712158864009943/200000000000000000)⟩ ⟨(13983/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0253720418, Lean charge ≤ 0.0253720418. -/
def b010_5 : PairBlock :=
  ⟨.square (14011/41600) (66739771597087471/200000000000000000) (563198896084025251/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(469/1600), (473/1600), (250000000000000149/250000000000000000), (21/50), (93197/500000), (165611025812725377/125000000000000000), (296324729091541/500000000000000000), 4, 4804036793, (6534283613254253/40000000000000000), 20, [((294097/1000000), (3310505695343169/1000000000000000000)), ((296041/1000000), (9898819044920197/1000000000000000000)), ((59597/200000), (16444010467514499/1000000000000000000))]⟩,
   (469/1600), 700, (5074408354625801/200000000000000000)⟩

theorem b010_5_check : b010_5.check r 232 = true := by decide +kernel

def b010_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1388987079036570953027/10000000000000000000000), (21/50), (1000000000000000595131074101849/1000000000000000000000000000000), (33299557657398083635017234837/25000000000000000000000000000), (147447533972121660921721/100000000000000000000000000000)⟩
theorem b010_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((66739771597087471/200000000000000000):ℚ):ℝ)*ℓ + (((563198896084025251/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14011/41600):ℚ)*ℓ)) (Real.exp (((469/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14011/41600) (469/1600) (598/5) b010_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14011/41600) (469/1600) (598/5) b010_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((66739771597087471/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14011/41600) (469/1600) (598/5) b010_5_w := by decide +kernel
  have ed : ((563198896084025251/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14011/41600) (469/1600) (598/5) b010_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  LocalHeight.absolute pe context job10 s10_16 b010_5 (14011/41600) (250073457718673987/250000000000000000) ⟨(66739771597087471/200000000000000000),(563198896084025251/500000000000000000),(177229370117733251/1000000000000000000),(2915148399105651021/1000000000000000000),(12696395572013697/1000000000000000000)⟩ ⟨(14011/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  LocalHeight.absolute pe context job10 s10_17 b010_5 (14011/41600) (250073457718673987/250000000000000000) ⟨(66739771597087471/200000000000000000),(563198896084025251/500000000000000000),(1194432234359223/6250000000000000),(2915148399105651021/1000000000000000000),(13690718752825029/1000000000000000000)⟩ ⟨(14011/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  LocalHeight.absolute pe context job10 s10_18 b010_5 (14011/41600) (250073457718673987/250000000000000000) ⟨(66739771597087471/200000000000000000),(563198896084025251/500000000000000000),(41215189169981221/200000000000000000),(2915148399105651021/1000000000000000000),(3690728185527597/250000000000000000)⟩ ⟨(14011/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0222976556, Lean charge ≤ 0.0222976556. -/
def b010_6 : PairBlock :=
  ⟨.square (13931/41600) (332037412036571903/1000000000000000000) (1134871103040541831/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(469/1600), (473/1600), (250000000000000149/250000000000000000), (21/50), (93197/500000), (165611025812725377/125000000000000000), (296324729091541/500000000000000000), 4, 4804036793, (6534283613254253/40000000000000000), 20, [((294097/1000000), (3310505695343169/1000000000000000000)), ((296041/1000000), (9898819044920197/1000000000000000000)), ((59597/200000), (16444010467514499/1000000000000000000))]⟩,
   (469/1600), 700, (22297655600495451/1000000000000000000)⟩

theorem b010_6_check : b010_6.check r 232 = true := by decide +kernel

def b010_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1331725452385323582309/10000000000000000000000), (21/50), (1000000000000000595131074101849/1000000000000000000000000000000), (166497612053003757263317626057/125000000000000000000000000000), (795982332080912227457981/500000000000000000000000000000)⟩
theorem b010_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332037412036571903/1000000000000000000):ℚ):ℝ)*ℓ + (((1134871103040541831/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13931/41600):ℚ)*ℓ)) (Real.exp (((469/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13931/41600) (469/1600) (598/5) b010_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13931/41600) (469/1600) (598/5) b010_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332037412036571903/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13931/41600) (469/1600) (598/5) b010_6_w := by decide +kernel
  have ed : ((1134871103040541831/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13931/41600) (469/1600) (598/5) b010_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  LocalHeight.absolute pe context job10 s10_19 b010_6 (13931/41600) (250073457718673987/250000000000000000) ⟨(332037412036571903/1000000000000000000),(1134871103040541831/1000000000000000000),(2745350812171179/31250000000000000),(585746731741022903/200000000000000000),(3176131621879173/500000000000000000)⟩ ⟨(13931/41600),0,(136779506268606487/200000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  LocalHeight.absolute pe context job10 s10_20 b010_6 (13931/41600) (250073457718673987/250000000000000000) ⟨(332037412036571903/1000000000000000000),(1134871103040541831/1000000000000000000),(94731329083979707/1000000000000000000),(585746731741022903/200000000000000000),(6849743222076549/1000000000000000000)⟩ ⟨(13931/41600),0,(710172642140901943/1000000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  LocalHeight.absolute pe context job10 s10_21 b010_6 (13931/41600) (250073457718673987/250000000000000000) ⟨(332037412036571903/1000000000000000000),(1134871103040541831/1000000000000000000),(51075125070491971/500000000000000000),(585746731741022903/200000000000000000),(7386183539305559/1000000000000000000)⟩ ⟨(13931/41600),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  LocalHeight.absolute pe context job10 s10_22 b010_6 (13931/41600) (250073457718673987/250000000000000000) ⟨(332037412036571903/1000000000000000000),(1134871103040541831/1000000000000000000),(11015018689978697/100000000000000000),(585746731741022903/200000000000000000),(995579423701547/125000000000000000)⟩ ⟨(13931/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  LocalHeight.absolute pe context job10 s10_23 b010_6 (13931/41600) (250073457718673987/250000000000000000) ⟨(332037412036571903/1000000000000000000),(1134871103040541831/1000000000000000000),(118776641832128671/1000000000000000000),(585746731741022903/200000000000000000),(214709723065689/25000000000000000)⟩ ⟨(13931/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0231340789, Lean charge ≤ 0.0231340789. -/
def b010_7 : PairBlock :=
  ⟨.square (13959/41600) (41621241048480253/125000000000000000) (1144469373982554513/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(473/1600), (477/1600), (500000000000000221/500000000000000000), (21/50), (91947/500000), (331035718032403071/250000000000000000), (654760655865643/1000000000000000000), 3, 3562478687, (163324424370459127/1000000000000000000), 20, [((73993/250000), (586548004459307/500000000000000000)), ((148333/500000), (1757583809171633/500000000000000000)), ((3717/12500), (5851766742800249/1000000000000000000))]⟩,
   (473/1600), 700, (23134078923315651/1000000000000000000)⟩

theorem b010_7_check : b010_7.check r 232 = true := by decide +kernel

def b010_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158359767499178990079/1250000000000000000000), (21/50), (31250000000000013791407745231/31250000000000000000000000000), (66599070111010233256526793333/50000000000000000000000000000), (309962996588914491068889/200000000000000000000000000000)⟩
theorem b010_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41621241048480253/125000000000000000):ℚ):ℝ)*ℓ + (((1144469373982554513/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13959/41600):ℚ)*ℓ)) (Real.exp (((473/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13959/41600) (473/1600) (598/5) b010_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13959/41600) (473/1600) (598/5) b010_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41621241048480253/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13959/41600) (473/1600) (598/5) b010_7_w := by decide +kernel
  have ed : ((1144469373982554513/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13959/41600) (473/1600) (598/5) b010_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  LocalHeight.absolute pe context job10 s10_24 b010_7 (13959/41600) (250073457718673987/250000000000000000) ⟨(41621241048480253/125000000000000000),(1144469373982554513/1000000000000000000),(177229370117733251/1000000000000000000),(1460039118963418483/500000000000000000),(3184816704944883/250000000000000000)⟩ ⟨(13959/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  LocalHeight.absolute pe context job10 s10_25 b010_7 (13959/41600) (250073457718673987/250000000000000000) ⟨(41621241048480253/125000000000000000),(1144469373982554513/1000000000000000000),(1194432234359223/6250000000000000),(1460039118963418483/500000000000000000),(13736947479113181/1000000000000000000)⟩ ⟨(13959/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  LocalHeight.absolute pe context job10 s10_26 b010_7 (13959/41600) (250073457718673987/250000000000000000) ⟨(41621241048480253/125000000000000000),(1144469373982554513/1000000000000000000),(41215189169981221/200000000000000000),(1460039118963418483/500000000000000000),(14812761889163391/1000000000000000000)⟩ ⟨(13959/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0201346529, Lean charge ≤ 0.0201346529. -/
def b010_8 : PairBlock :=
  ⟨.square (13879/41600) (331284978948731779/1000000000000000000) (115297427370422843/100000000000000000) (250073457718673987/250000000000000000),
   ⟨(473/1600), (477/1600), (500000000000000221/500000000000000000), (21/50), (91947/500000), (331035718032403071/250000000000000000), (654760655865643/1000000000000000000), 3, 3562478687, (163324424370459127/1000000000000000000), 20, [((73993/250000), (586548004459307/500000000000000000)), ((148333/500000), (1757583809171633/500000000000000000)), ((3717/12500), (5851766742800249/1000000000000000000))]⟩,
   (473/1600), 700, (20134652941195889/1000000000000000000)⟩

theorem b010_8_check : b010_8.check r 232 = true := by decide +kernel

def b010_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (302350647106061965137/2500000000000000000000), (21/50), (31250000000000013791407745231/31250000000000000000000000000), (332994980077409834178032922663/250000000000000000000000000000), (1673307530055273989025779/1000000000000000000000000000000)⟩
theorem b010_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((331284978948731779/1000000000000000000):ℚ):ℝ)*ℓ + (((115297427370422843/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13879/41600):ℚ)*ℓ)) (Real.exp (((473/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13879/41600) (473/1600) (598/5) b010_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13879/41600) (473/1600) (598/5) b010_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((331284978948731779/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13879/41600) (473/1600) (598/5) b010_8_w := by decide +kernel
  have ed : ((115297427370422843/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13879/41600) (473/1600) (598/5) b010_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  LocalHeight.absolute pe context job10 s10_27 b010_8 (13879/41600) (250073457718673987/250000000000000000) ⟨(331284978948731779/1000000000000000000),(115297427370422843/100000000000000000),(2745350812171179/31250000000000000),(2933909638564988751/1000000000000000000),(6374681724899303/1000000000000000000)⟩ ⟨(13879/41600),0,(136779506268606487/200000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  LocalHeight.absolute pe context job10 s10_28 b010_8 (13879/41600) (250073457718673987/250000000000000000) ⟨(331284978948731779/1000000000000000000),(115297427370422843/100000000000000000),(94731329083979707/1000000000000000000),(2933909638564988751/1000000000000000000),(1718479353832229/250000000000000000)⟩ ⟨(13879/41600),0,(710172642140901943/1000000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  LocalHeight.absolute pe context job10 s10_29 b010_8 (13879/41600) (250073457718673987/250000000000000000) ⟨(331284978948731779/1000000000000000000),(115297427370422843/100000000000000000),(51075125070491971/500000000000000000),(2933909638564988751/1000000000000000000),(148245018878989/20000000000000000)⟩ ⟨(13879/41600),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  LocalHeight.absolute pe context job10 s10_30 b010_8 (13879/41600) (250073457718673987/250000000000000000) ⟨(331284978948731779/1000000000000000000),(115297427370422843/100000000000000000),(11015018689978697/100000000000000000),(2933909638564988751/1000000000000000000),(7992744273237763/1000000000000000000)⟩ ⟨(13879/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  LocalHeight.absolute pe context job10 s10_31 b010_8 (13879/41600) (250073457718673987/250000000000000000) ⟨(331284978948731779/1000000000000000000),(115297427370422843/100000000000000000),(118776641832128671/1000000000000000000),(2933909638564988751/1000000000000000000),(8618699164458661/1000000000000000000)⟩ ⟨(13879/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0210265435, Lean charge ≤ 0.0210265435. -/
def b010_9 : PairBlock :=
  ⟨.square (13907/41600) (41523900005584589/125000000000000000) (1162455589630103087/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(477/1600), (481/1600), (125000000000000041/125000000000000000), (21/50), (90697/500000), (165414928098178143/125000000000000000), (361690633940619/500000000000000000), 3, 2641789591, (20415554241438651/125000000000000000), 20, [((477/3200), (-346573590279972143/500000000000000000))]⟩,
   (477/1600), 700, (21026543514245419/1000000000000000000)⟩

theorem b010_9_check : b010_9.check r 232 = true := by decide +kernel

def b010_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (229069121137612214523/2000000000000000000000), (21/50), (1000000000000000327268741850591/1000000000000000000000000000000), (332995112987481065045036721981/250000000000000000000000000000), (1629004172978318321092673/1000000000000000000000000000000)⟩
theorem b010_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41523900005584589/125000000000000000):ℚ):ℝ)*ℓ + (((1162455589630103087/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13907/41600):ℚ)*ℓ)) (Real.exp (((477/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13907/41600) (477/1600) (598/5) b010_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13907/41600) (477/1600) (598/5) b010_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41523900005584589/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13907/41600) (477/1600) (598/5) b010_9_w := by decide +kernel
  have ed : ((1162455589630103087/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13907/41600) (477/1600) (598/5) b010_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  LocalHeight.absolute pe context job10 s10_32 b010_9 (13907/41600) (250073457718673987/250000000000000000) ⟨(41523900005584589/125000000000000000),(1162455589630103087/1000000000000000000),(177229370117733251/1000000000000000000),(585091392682815653/200000000000000000),(3196533170612487/250000000000000000)⟩ ⟨(13907/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  LocalHeight.absolute pe context job10 s10_33 b010_9 (13907/41600) (250073457718673987/250000000000000000) ⟨(41523900005584589/125000000000000000),(1162455589630103087/1000000000000000000),(1194432234359223/6250000000000000),(585091392682815653/200000000000000000),(13787483660133211/1000000000000000000)⟩ ⟨(13907/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  LocalHeight.absolute pe context job10 s10_34 b010_9 (13907/41600) (250073457718673987/250000000000000000) ⟨(41523900005584589/125000000000000000),(1162455589630103087/1000000000000000000),(41215189169981221/200000000000000000),(585091392682815653/200000000000000000),(14867255830948899/1000000000000000000)⟩ ⟨(13907/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0180997492, Lean charge ≤ 0.0180997492. -/
def b010_10 : PairBlock :=
  ⟨.square (13827/41600) (82620714456071739/250000000000000000) (1170992311973186549/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(477/1600), (481/1600), (125000000000000041/125000000000000000), (21/50), (90697/500000), (165414928098178143/125000000000000000), (361690633940619/500000000000000000), 3, 2641789591, (20415554241438651/125000000000000000), 20, [((477/3200), (-346573590279972143/500000000000000000))]⟩,
   (477/1600), 700, (4524937295457019/250000000000000000)⟩

theorem b010_10_check : b010_10.check r 232 = true := by decide +kernel

def b010_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (271913631197012652311/2500000000000000000000), (21/50), (1000000000000000327268741850591/1000000000000000000000000000000), (33299472357995154269881526883/25000000000000000000000000000), (175880668281910039491039/100000000000000000000000000000)⟩
theorem b010_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((82620714456071739/250000000000000000):ℚ):ℝ)*ℓ + (((1170992311973186549/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13827/41600):ℚ)*ℓ)) (Real.exp (((477/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13827/41600) (477/1600) (598/5) b010_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13827/41600) (477/1600) (598/5) b010_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((82620714456071739/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13827/41600) (477/1600) (598/5) b010_10_w := by decide +kernel
  have ed : ((1170992311973186549/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13827/41600) (477/1600) (598/5) b010_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  LocalHeight.absolute pe context job10 s10_35 b010_10 (13827/41600) (250073457718673987/250000000000000000) ⟨(82620714456071739/250000000000000000),(1170992311973186549/1000000000000000000),(2745350812171179/31250000000000000),(293953932801597261/100000000000000000),(6399114291127887/1000000000000000000)⟩ ⟨(13827/41600),0,(136779506268606487/200000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  LocalHeight.absolute pe context job10 s10_36 b010_10 (13827/41600) (250073457718673987/250000000000000000) ⟨(82620714456071739/250000000000000000),(1170992311973186549/1000000000000000000),(94731329083979707/1000000000000000000),(293953932801597261/100000000000000000),(3450131713764813/500000000000000000)⟩ ⟨(13827/41600),0,(710172642140901943/1000000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  LocalHeight.absolute pe context job10 s10_37 b010_10 (13827/41600) (250073457718673987/250000000000000000) ⟨(82620714456071739/250000000000000000),(1170992311973186549/1000000000000000000),(51075125070491971/500000000000000000),(293953932801597261/100000000000000000),(465041265899459/62500000000000000)⟩ ⟨(13827/41600),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  LocalHeight.absolute pe context job10 s10_38 b010_10 (13827/41600) (250073457718673987/250000000000000000) ⟨(82620714456071739/250000000000000000),(1170992311973186549/1000000000000000000),(11015018689978697/100000000000000000),(293953932801597261/100000000000000000),(2005844617482227/250000000000000000)⟩ ⟨(13827/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  LocalHeight.absolute pe context job10 s10_39 b010_10 (13827/41600) (250073457718673987/250000000000000000) ⟨(82620714456071739/250000000000000000),(1170992311973186549/1000000000000000000),(118776641832128671/1000000000000000000),(293953932801597261/100000000000000000),(4325866245117563/500000000000000000)⟩ ⟨(13827/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.019045095, Lean charge ≤ 0.019045095. -/
def b010_11 : PairBlock :=
  ⟨.square (2771/8320) (331363321660305187/1000000000000000000) (118035835894256181/100000000000000000) (250073457718673987/250000000000000000),
   ⟨(481/1600), (97/320), (1000000000000000243/1000000000000000000), (21/50), (89447/500000), (330602419506882321/250000000000000000), (799193497705893/1000000000000000000), 3, 1959043929, (81662223412338769/500000000000000000), 20, [((481/3200), (-346573590279972143/500000000000000000))]⟩,
   (481/1600), 700, (9522547519158991/500000000000000000)⟩

theorem b010_11_check : b010_11.check r 232 = true := by decide +kernel

def b010_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (102437649169835563023/1000000000000000000000), (21/50), (62500000000000015168075933329/62500000000000000000000000000), (83248715820295591528645246221/62500000000000000000000000000), (428059901469490451584593/250000000000000000000000000000)⟩
theorem b010_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((331363321660305187/1000000000000000000):ℚ):ℝ)*ℓ + (((118035835894256181/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2771/8320):ℚ)*ℓ)) (Real.exp (((481/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2771/8320) (481/1600) (598/5) b010_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2771/8320) (481/1600) (598/5) b010_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((331363321660305187/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2771/8320) (481/1600) (598/5) b010_11_w := by decide +kernel
  have ed : ((118035835894256181/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2771/8320) (481/1600) (598/5) b010_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  LocalHeight.absolute pe context job10 s10_40 b010_11 (2771/8320) (250073457718673987/250000000000000000) ⟨(331363321660305187/1000000000000000000),(118035835894256181/100000000000000000),(177229370117733251/1000000000000000000),(1465641869641215901/500000000000000000),(12837007316716763/1000000000000000000)⟩ ⟨(2771/8320),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  LocalHeight.absolute pe context job10 s10_41 b010_11 (2771/8320) (250073457718673987/250000000000000000) ⟨(331363321660305187/1000000000000000000),(118035835894256181/100000000000000000),(1194432234359223/6250000000000000),(1465641869641215901/500000000000000000),(3460585640315947/250000000000000000)⟩ ⟨(2771/8320),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  LocalHeight.absolute pe context job10 s10_42 b010_11 (2771/8320) (250073457718673987/250000000000000000) ⟨(331363321660305187/1000000000000000000),(118035835894256181/100000000000000000),(41215189169981221/200000000000000000),(1465641869641215901/500000000000000000),(597056441134387/40000000000000000)⟩ ⟨(2771/8320),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  LocalHeight.absolute pe context job10 s10_43 b010_11 (2771/8320) (250073457718673987/250000000000000000) ⟨(331363321660305187/1000000000000000000),(118035835894256181/100000000000000000),(222214864080986673/1000000000000000000),(1465641869641215901/500000000000000000),(8047689370548137/500000000000000000)⟩ ⟨(2771/8320),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0161886071, Lean charge ≤ 0.0161886071. -/
def b010_12 : PairBlock :=
  ⟨.square (551/1664) (164815847434083551/500000000000000000) (118892714017235839/100000000000000000) (250073457718673987/250000000000000000),
   ⟨(481/1600), (97/320), (1000000000000000243/1000000000000000000), (21/50), (89447/500000), (330602419506882321/250000000000000000), (799193497705893/1000000000000000000), 3, 1959043929, (81662223412338769/500000000000000000), 20, [((481/3200), (-346573590279972143/500000000000000000))]⟩,
   (481/1600), 700, (809430353286511/50000000000000000)⟩

theorem b010_12_check : b010_12.check r 232 = true := by decide +kernel

def b010_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (120808532367340013127/1250000000000000000000), (21/50), (62500000000000015168075933329/62500000000000000000000000000), (332994453976524996076468321473/250000000000000000000000000000), (1848674491667974510559509/1000000000000000000000000000000)⟩
theorem b010_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164815847434083551/500000000000000000):ℚ):ℝ)*ℓ + (((118892714017235839/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((551/1664):ℚ)*ℓ)) (Real.exp (((481/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (551/1664) (481/1600) (598/5) b010_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (551/1664) (481/1600) (598/5) b010_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164815847434083551/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (551/1664) (481/1600) (598/5) b010_12_w := by decide +kernel
  have ed : ((118892714017235839/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (551/1664) (481/1600) (598/5) b010_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  LocalHeight.absolute pe context job10 s10_44 b010_12 (551/1664) (250073457718673987/250000000000000000) ⟨(164815847434083551/500000000000000000),(118892714017235839/100000000000000000),(94731329083979707/1000000000000000000),(736405526523316289/250000000000000000),(1732197621602069/250000000000000000)⟩ ⟨(551/1664),0,(710172642140901943/1000000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  LocalHeight.absolute pe context job10 s10_45 b010_12 (551/1664) (250073457718673987/250000000000000000) ⟨(164815847434083551/500000000000000000),(118892714017235839/100000000000000000),(51075125070491971/500000000000000000),(736405526523316289/250000000000000000),(1494284284206817/200000000000000000)⟩ ⟨(551/1664),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  LocalHeight.absolute pe context job10 s10_46 b010_12 (551/1664) (250073457718673987/250000000000000000) ⟨(164815847434083551/500000000000000000),(118892714017235839/100000000000000000),(11015018689978697/100000000000000000),(736405526523316289/250000000000000000),(4028274354679173/500000000000000000)⟩ ⟨(551/1664),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  LocalHeight.absolute pe context job10 s10_47 b010_12 (551/1664) (250073457718673987/250000000000000000) ⟨(164815847434083551/500000000000000000),(118892714017235839/100000000000000000),(118776641832128671/1000000000000000000),(736405526523316289/250000000000000000),(4343750234963993/500000000000000000)⟩ ⟨(551/1664),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0148745231, Lean charge ≤ 0.0148745231. -/
def b010_13 : PairBlock :=
  ⟨.square (7952484766666666666666680433/24062272000000000000000041600) (329295617203480319/1000000000000000000) (120401922460930261/100000000000000000) (250073457718673987/250000000000000000),
   ⟨(97/320), (304392605431/1000000000000), (50000000000000009/50000000000000000), (21/50), (17701/100000), (165207702398668593/125000000000000000), (430765867110469/500000000000000000), 3, 1563817837, (163324459433031273/1000000000000000000), 20, [((97/640), (-346573590279972143/500000000000000000))]⟩,
   (97/320), 700, (1487452308646657/100000000000000000)⟩

theorem b010_13_check : b010_13.check r 232 = true := by decide +kernel

def b010_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (864493097110938685233/10000000000000000000000), (21/50), (1000000000000000179968470902157/1000000000000000000000000000000), (332994312056373182737150074669/250000000000000000000000000000), (1895981208939087616641777/1000000000000000000000000000000)⟩
theorem b010_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329295617203480319/1000000000000000000):ℚ):ℝ)*ℓ + (((120401922460930261/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7952484766666666666666680433/24062272000000000000000041600):ℚ)*ℓ)) (Real.exp (((97/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (7952484766666666666666680433/24062272000000000000000041600) (97/320) (598/5) b010_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (7952484766666666666666680433/24062272000000000000000041600) (97/320) (598/5) b010_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329295617203480319/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (7952484766666666666666680433/24062272000000000000000041600) (97/320) (598/5) b010_13_w := by decide +kernel
  have ed : ((120401922460930261/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (7952484766666666666666680433/24062272000000000000000041600) (97/320) (598/5) b010_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  LocalHeight.absolute pe context job10 s10_48 b010_13 (7952484766666666666666680433/24062272000000000000000041600) (250073457718673987/250000000000000000) ⟨(329295617203480319/1000000000000000000),(120401922460930261/100000000000000000),(94329779173356741/1000000000000000000),(294745383067421869/100000000000000000),(6907957500554397/1000000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(35433294675809863/50000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  LocalHeight.absolute pe context job10 s10_49 b010_13 (7952484766666666666666680433/24062272000000000000000041600) (250073457718673987/250000000000000000) ⟨(329295617203480319/1000000000000000000),(120401922460930261/100000000000000000),(50858626346094983/500000000000000000),(294745383067421869/100000000000000000),(3724478445875897/500000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(735892596373631081/1000000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  LocalHeight.absolute pe context job10 s10_50 b010_13 (7952484766666666666666680433/24062272000000000000000041600) (250073457718673987/250000000000000000) ⟨(329295617203480319/1000000000000000000),(120401922460930261/100000000000000000),(54841639543290413/500000000000000000),(294745383067421869/100000000000000000),(4016162430843231/500000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(764165339904489877/1000000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  LocalHeight.absolute pe context job10 s10_51 b010_13 (7952484766666666666666680433/24062272000000000000000041600) (250073457718673987/250000000000000000) ⟨(329295617203480319/1000000000000000000),(120401922460930261/100000000000000000),(29568291987767421/250000000000000000),(294745383067421869/100000000000000000),(8661379522159309/1000000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(793524312636051039/1000000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  LocalHeight.absolute pe context job10 s10_52 b010_13 (7952484766666666666666680433/24062272000000000000000041600) (250073457718673987/250000000000000000) ⟨(329295617203480319/1000000000000000000),(120401922460930261/100000000000000000),(118776641832128671/1000000000000000000),(294745383067421869/100000000000000000),(8698249916678127/1000000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0162939488, Lean charge ≤ 0.0162939488. -/
def b011_14 : PairBlock :=
  ⟨.square (13777/41600) (165016138804456949/500000000000000000) (30178643791592147/25000000000000000) (250073457718673987/250000000000000000),
   ⟨(30439260543/100000000000), (491/1600), (200000000000000031/200000000000000000), (21/50), (35027/200000), (330214802181096711/250000000000000000), (928399272967763/1000000000000000000), 3, 1249670808, (81662237571843201/500000000000000000), 20, [((30439260543/200000000000), (-346573590279972143/500000000000000000))]⟩,
   (281706833333333333333333819/925472000000000000000001600), 700, (4073487203598139/250000000000000000)⟩

theorem b011_14_check : b011_14.check r 232 = true := by decide +kernel

def b011_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (843373133618956014681/10000000000000000000000), (21/50), (250000000000000038662947143207/250000000000000000000000000000), (66598892919244572331932402999/50000000000000000000000000000), (369026918475889355865667/200000000000000000000000000000)⟩
theorem b011_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((165016138804456949/500000000000000000):ℚ):ℝ)*ℓ + (((30178643791592147/25000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13777/41600):ℚ)*ℓ)) (Real.exp (((281706833333333333333333819/925472000000000000000001600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13777/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13777/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((165016138804456949/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13777/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_14_w := by decide +kernel
  have ed : ((30178643791592147/25000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13777/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_0 :=
  LocalHeight.absolute pe context job11 s11_0 b011_14 (13777/41600) (250073457718673987/250000000000000000) ⟨(165016138804456949/500000000000000000),(30178643791592147/25000000000000000),(177229370117733251/1000000000000000000),(2940843815851334511/1000000000000000000),(1292070927359947/100000000000000000)⟩ ⟨(13777/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  LocalHeight.absolute pe context job11 s11_1 b011_14 (13777/41600) (250073457718673987/250000000000000000) ⟨(165016138804456949/500000000000000000),(30178643791592147/25000000000000000),(1194432234359223/6250000000000000),(2940843815851334511/1000000000000000000),(6966299834804709/500000000000000000)⟩ ⟨(13777/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  LocalHeight.absolute pe context job11 s11_2 b011_14 (13777/41600) (250073457718673987/250000000000000000) ⟨(165016138804456949/500000000000000000),(30178643791592147/25000000000000000),(41215189169981221/200000000000000000),(2940843815851334511/1000000000000000000),(15023736657416717/1000000000000000000)⟩ ⟨(13777/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  LocalHeight.absolute pe context job11 s11_3 b011_14 (13777/41600) (250073457718673987/250000000000000000) ⟨(165016138804456949/500000000000000000),(30178643791592147/25000000000000000),(222214864080986673/1000000000000000000),(2940843815851334511/1000000000000000000),(1620032646482653/100000000000000000)⟩ ⟨(13777/41600),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0135403077, Lean charge ≤ 0.0135403077. -/
def b011_15 : PairBlock :=
  ⟨.square (13697/41600) (82066452571551891/250000000000000000) (607881534875636343/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(30439260543/100000000000), (491/1600), (200000000000000031/200000000000000000), (21/50), (35027/200000), (330214802181096711/250000000000000000), (928399272967763/1000000000000000000), 3, 1249670808, (81662237571843201/500000000000000000), 20, [((30439260543/200000000000), (-346573590279972143/500000000000000000))]⟩,
   (281706833333333333333333819/925472000000000000000001600), 700, (6770153872164373/500000000000000000)⟩

theorem b011_15_check : b011_15.check r 232 = true := by decide +kernel

def b011_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (39256804526058883531/500000000000000000000), (21/50), (250000000000000038662947143207/250000000000000000000000000000), (83248505880875441044172716239/62500000000000000000000000000), (498039708186318609094587/250000000000000000000000000000)⟩
theorem b011_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((82066452571551891/250000000000000000):ℚ):ℝ)*ℓ + (((607881534875636343/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13697/41600):ℚ)*ℓ)) (Real.exp (((281706833333333333333333819/925472000000000000000001600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13697/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13697/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((82066452571551891/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13697/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_15_w := by decide +kernel
  have ed : ((607881534875636343/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13697/41600) (281706833333333333333333819/925472000000000000000001600) (598/5) b011_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  LocalHeight.absolute pe context job11 s11_4 b011_15 (13697/41600) (250073457718673987/250000000000000000) ⟨(82066452571551891/250000000000000000),(607881534875636343/500000000000000000),(94731329083979707/1000000000000000000),(591115378729786283/200000000000000000),(1395121989794329/200000000000000000)⟩ ⟨(13697/41600),0,(710172642140901943/1000000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  LocalHeight.absolute pe context job11 s11_5 b011_15 (13697/41600) (250073457718673987/250000000000000000) ⟨(82066452571551891/250000000000000000),(607881534875636343/500000000000000000),(51075125070491971/500000000000000000),(591115378729786283/200000000000000000),(7521907568104551/1000000000000000000)⟩ ⟨(13697/41600),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  LocalHeight.absolute pe context job11 s11_6 b011_15 (13697/41600) (250073457718673987/250000000000000000) ⟨(82066452571551891/250000000000000000),(607881534875636343/500000000000000000),(11015018689978697/100000000000000000),(591115378729786283/200000000000000000),(8110988698765977/1000000000000000000)⟩ ⟨(13697/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  LocalHeight.absolute pe context job11 s11_7 b011_15 (13697/41600) (250073457718673987/250000000000000000) ⟨(82066452571551891/250000000000000000),(607881534875636343/500000000000000000),(118776641832128671/1000000000000000000),(591115378729786283/200000000000000000),(8746203948380527/1000000000000000000)⟩ ⟨(13697/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0146158897, Lean charge ≤ 0.0146158897. -/
def b011_16 : PairBlock :=
  ⟨.square (549/1664) (329082708784572309/1000000000000000000) (1224762425380839591/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(491/1600), (99/320), (200000000000000023/200000000000000000), (21/50), (43161/250000), (329924010101546343/250000000000000000), (1025329966151219/1000000000000000000), 3, 927703188, (163324502286237731/1000000000000000000), 20, [((491/3200), (-346573590279972143/500000000000000000))]⟩,
   (491/1600), 700, (7307944833659529/500000000000000000)⟩

theorem b011_16_check : b011_16.check r 232 = true := by decide +kernel

def b011_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (144867201123457513077/2000000000000000000000), (21/50), (500000000000000057462611029187/500000000000000000000000000000), (166497090879894919433635392993/125000000000000000000000000000), (969706701693522121535669/500000000000000000000000000000)⟩
theorem b011_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329082708784572309/1000000000000000000):ℚ):ℝ)*ℓ + (((1224762425380839591/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((549/1664):ℚ)*ℓ)) (Real.exp (((491/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (549/1664) (491/1600) (598/5) b011_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (549/1664) (491/1600) (598/5) b011_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329082708784572309/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (549/1664) (491/1600) (598/5) b011_16_w := by decide +kernel
  have ed : ((1224762425380839591/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (549/1664) (491/1600) (598/5) b011_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  LocalHeight.absolute pe context job11 s11_8 b011_16 (549/1664) (250073457718673987/250000000000000000) ⟨(329082708784572309/1000000000000000000),(1224762425380839591/1000000000000000000),(177229370117733251/1000000000000000000),(1473904880136584881/500000000000000000),(3245469789488617/250000000000000000)⟩ ⟨(549/1664),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  LocalHeight.absolute pe context job11 s11_9 b011_16 (549/1664) (250073457718673987/250000000000000000) ⟨(329082708784572309/1000000000000000000),(1224762425380839591/1000000000000000000),(1194432234359223/6250000000000000),(1473904880136584881/500000000000000000),(13998560097362087/1000000000000000000)⟩ ⟨(549/1664),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  LocalHeight.absolute pe context job11 s11_10 b011_16 (549/1664) (250073457718673987/250000000000000000) ⟨(329082708784572309/1000000000000000000),(1224762425380839591/1000000000000000000),(41215189169981221/200000000000000000),(1473904880136584881/500000000000000000),(943428925115333/62500000000000000)⟩ ⟨(549/1664),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  LocalHeight.absolute pe context job11 s11_11 b011_16 (549/1664) (250073457718673987/250000000000000000) ⟨(329082708784572309/1000000000000000000),(1224762425380839591/1000000000000000000),(222214864080986673/1000000000000000000),(1473904880136584881/500000000000000000),(2034627860131407/125000000000000000)⟩ ⟨(549/1664),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_16 (549/1664) (250073457718673987/250000000000000000) ⟨(329082708784572309/1000000000000000000),(1224762425380839591/1000000000000000000),(239617708000217241/1000000000000000000),(1473904880136584881/500000000000000000),(8775882144416621/500000000000000000)⟩ ⟨(549/1664),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0119309393, Lean charge ≤ 0.0119309393. -/
def b011_17 : PairBlock :=
  ⟨.square (2729/8320) (163646664033545447/500000000000000000) (616706202065079547/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(491/1600), (99/320), (200000000000000023/200000000000000000), (21/50), (43161/250000), (329924010101546343/250000000000000000), (1025329966151219/1000000000000000000), 3, 927703188, (163324502286237731/1000000000000000000), 20, [((491/3200), (-346573590279972143/500000000000000000))]⟩,
   (491/1600), 700, (477237573628079/40000000000000000)⟩

theorem b011_17_check : b011_17.check r 232 = true := by decide +kernel

def b011_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (83234709158045277203/1250000000000000000000), (21/50), (500000000000000057462611029187/500000000000000000000000000000), (332993718150061476602199082923/250000000000000000000000000000), (2093949979507799266972359/1000000000000000000000000000000)⟩
theorem b011_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163646664033545447/500000000000000000):ℚ):ℝ)*ℓ + (((616706202065079547/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2729/8320):ℚ)*ℓ)) (Real.exp (((491/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2729/8320) (491/1600) (598/5) b011_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2729/8320) (491/1600) (598/5) b011_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163646664033545447/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2729/8320) (491/1600) (598/5) b011_17_w := by decide +kernel
  have ed : ((616706202065079547/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2729/8320) (491/1600) (598/5) b011_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_17 (2729/8320) (250073457718673987/250000000000000000) ⟨(163646664033545447/500000000000000000),(616706202065079547/500000000000000000),(51075125070491971/500000000000000000),(592562328454846297/200000000000000000),(1889677696865031/250000000000000000)⟩ ⟨(2729/8320),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_17 (2729/8320) (250073457718673987/250000000000000000) ⟨(163646664033545447/500000000000000000),(616706202065079547/500000000000000000),(11015018689978697/100000000000000000),(592562328454846297/200000000000000000),(8150674176627609/1000000000000000000)⟩ ⟨(2729/8320),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_17 (2729/8320) (250073457718673987/250000000000000000) ⟨(163646664033545447/500000000000000000),(616706202065079547/500000000000000000),(118776641832128671/1000000000000000000),(592562328454846297/200000000000000000),(8788997409949471/1000000000000000000)⟩ ⟨(2729/8320),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0130514584, Lean charge ≤ 0.0130514584. -/
def b011_18 : PairBlock :=
  ⟨.square (13673/41600) (164043843980802733/500000000000000000) (124238765309479593/100000000000000000) (250073457718673987/250000000000000000),
   ⟨(99/320), (499/1600), (500000000000000043/500000000000000000), (21/50), (5317/31250), (329601638395954749/250000000000000000), (1132787201348417/1000000000000000000), 3, 687947028, (81662269500845687/500000000000000000), 20, [((99/640), (-346573590279972143/500000000000000000))]⟩,
   (99/320), 700, (6525729176750421/500000000000000000)⟩

theorem b011_18_check : b011_18.check r 232 = true := by decide +kernel

def b011_18_w : Q5.RestrictedCheck.SlabWit := ⟨26, (302620318594546548911/5000000000000000000000), (21/50), (200000000000000017044775959759/200000000000000000000000000000), (16649694223578748247856181071/12500000000000000000000000000), (101925473750584047939643/50000000000000000000000000000)⟩
theorem b011_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164043843980802733/500000000000000000):ℚ):ℝ)*ℓ + (((124238765309479593/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13673/41600):ℚ)*ℓ)) (Real.exp (((99/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13673/41600) (99/320) (598/5) b011_18_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13673/41600) (99/320) (598/5) b011_18_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164043843980802733/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13673/41600) (99/320) (598/5) b011_18_w := by decide +kernel
  have ed : ((124238765309479593/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13673/41600) (99/320) (598/5) b011_18_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_18 (13673/41600) (250073457718673987/250000000000000000) ⟨(164043843980802733/500000000000000000),(124238765309479593/100000000000000000),(177229370117733251/1000000000000000000),(2955205054056667461/1000000000000000000),(13046982259340951/1000000000000000000)⟩ ⟨(13673/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_18 (13673/41600) (250073457718673987/250000000000000000) ⟨(164043843980802733/500000000000000000),(124238765309479593/100000000000000000),(1194432234359223/6250000000000000),(2955205054056667461/1000000000000000000),(14068761773575113/1000000000000000000)⟩ ⟨(13673/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_18 (13673/41600) (250073457718673987/250000000000000000) ⟨(164043843980802733/500000000000000000),(124238765309479593/100000000000000000),(41215189169981221/200000000000000000),(2955205054056667461/1000000000000000000),(7585281174882447/500000000000000000)⟩ ⟨(13673/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_18 (13673/41600) (250073457718673987/250000000000000000) ⟨(164043843980802733/500000000000000000),(124238765309479593/100000000000000000),(222214864080986673/1000000000000000000),(2955205054056667461/1000000000000000000),(8179325434324279/500000000000000000)⟩ ⟨(13673/41600),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_18 (13673/41600) (250073457718673987/250000000000000000) ⟨(164043843980802733/500000000000000000),(124238765309479593/100000000000000000),(239617708000217241/1000000000000000000),(2955205054056667461/1000000000000000000),(17639785004178401/1000000000000000000)⟩ ⟨(13673/41600),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0104284044, Lean charge ≤ 0.0104284044. -/
def b011_19 : PairBlock :=
  ⟨.square (13593/41600) (163137691248764641/500000000000000000) (1251070537742932799/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(99/320), (499/1600), (500000000000000043/500000000000000000), (21/50), (5317/31250), (329601638395954749/250000000000000000), (1132787201348417/1000000000000000000), 3, 687947028, (81662269500845687/500000000000000000), 20, [((99/640), (-346573590279972143/500000000000000000))]⟩,
   (99/320), 700, (10428404373871189/1000000000000000000)⟩

theorem b011_19_check : b011_19.check r 232 = true := by decide +kernel

def b011_19_w : Q5.RestrictedCheck.SlabWit := ⟨26, (546559327450755420579/10000000000000000000000), (21/50), (200000000000000017044775959759/200000000000000000000000000000), (332993397173290688088588325623/250000000000000000000000000000), (2200942236437303803891459/1000000000000000000000000000000)⟩
theorem b011_19_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163137691248764641/500000000000000000):ℚ):ℝ)*ℓ + (((1251070537742932799/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13593/41600):ℚ)*ℓ)) (Real.exp (((99/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13593/41600) (99/320) (598/5) b011_19_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13593/41600) (99/320) (598/5) b011_19_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163137691248764641/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13593/41600) (99/320) (598/5) b011_19_w := by decide +kernel
  have ed : ((1251070537742932799/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13593/41600) (99/320) (598/5) b011_19_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_19 (13593/41600) (250073457718673987/250000000000000000) ⟨(163137691248764641/500000000000000000),(1251070537742932799/1000000000000000000),(51075125070491971/500000000000000000),(2970482357033559267/1000000000000000000),(7597832637254853/1000000000000000000)⟩ ⟨(13593/41600),0,(14749144675371487/20000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_19 (13593/41600) (250073457718673987/250000000000000000) ⟨(163137691248764641/500000000000000000),(1251070537742932799/1000000000000000000),(11015018689978697/100000000000000000),(2970482357033559267/1000000000000000000),(8192859869377331/1000000000000000000)⟩ ⟨(13593/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_19 (13593/41600) (250073457718673987/250000000000000000) ⟨(163137691248764641/500000000000000000),(1251070537742932799/1000000000000000000),(118776641832128671/1000000000000000000),(2970482357033559267/1000000000000000000),(8834486891712517/1000000000000000000)⟩ ⟨(13593/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0115979301, Lean charge ≤ 0.0115979301. -/
def b011_20 : PairBlock :=
  ⟨.square (13621/41600) (163523122975302687/500000000000000000) (157492196311231433/125000000000000000) (250073457718673987/250000000000000000),
   ⟨(499/1600), (503/1600), (15625000000000001/15625000000000000), (21/50), (41911/250000), (20577842581309053/15625000000000000), (78219139563649/62500000000000000), 3, 510153592, (40831147128209521/250000000000000000), 20, [((499/3200), (-346573590279972143/500000000000000000))]⟩,
   (499/1600), 700, (11597930127701263/1000000000000000000)⟩

theorem b011_20_check : b011_20.check r 232 = true := by decide +kernel

def b011_20_w : Q5.RestrictedCheck.SlabWit := ⟨26, (486653646743479809981/10000000000000000000000), (21/50), (200000000000000012639713994671/200000000000000000000000000000), (332993571993151452261925812969/250000000000000000000000000000), (2142668949515912691395677/1000000000000000000000000000000)⟩
theorem b011_20_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163523122975302687/500000000000000000):ℚ):ℝ)*ℓ + (((157492196311231433/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13621/41600):ℚ)*ℓ)) (Real.exp (((499/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13621/41600) (499/1600) (598/5) b011_20_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13621/41600) (499/1600) (598/5) b011_20_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163523122975302687/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13621/41600) (499/1600) (598/5) b011_20_w := by decide +kernel
  have ed : ((157492196311231433/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13621/41600) (499/1600) (598/5) b011_20_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_20 (13621/41600) (250073457718673987/250000000000000000) ⟨(163523122975302687/500000000000000000),(157492196311231433/125000000000000000),(177229370117733251/1000000000000000000),(296305053276665833/100000000000000000),(819764484343687/62500000000000000)⟩ ⟨(13621/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_20 (13621/41600) (250073457718673987/250000000000000000) ⟨(163523122975302687/500000000000000000),(157492196311231433/125000000000000000),(1194432234359223/6250000000000000),(296305053276665833/100000000000000000),(2828686912923339/200000000000000000)⟩ ⟨(13621/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_20 (13621/41600) (250073457718673987/250000000000000000) ⟨(163523122975302687/500000000000000000),(157492196311231433/125000000000000000),(41215189169981221/200000000000000000),(296305053276665833/100000000000000000),(1525108316961807/100000000000000000)⟩ ⟨(13621/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_20 (13621/41600) (250073457718673987/250000000000000000) ⟨(163523122975302687/500000000000000000),(157492196311231433/125000000000000000),(222214864080986673/1000000000000000000),(296305053276665833/100000000000000000),(16445477707975043/1000000000000000000)⟩ ⟨(13621/41600),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_20 (13621/41600) (250073457718673987/250000000000000000) ⟨(163523122975302687/500000000000000000),(157492196311231433/125000000000000000),(239617708000217241/1000000000000000000),(296305053276665833/100000000000000000),(8866705860678779/500000000000000000)⟩ ⟨(13621/41600),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_20 (13621/41600) (250073457718673987/250000000000000000) ⟨(163523122975302687/500000000000000000),(157492196311231433/125000000000000000),(258383462441791277/1000000000000000000),(296305053276665833/100000000000000000),(19122210790306273/1000000000000000000)⟩ ⟨(13621/41600),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00903413222, Lean charge ≤ 0.00903413222. -/
def b011_21 : PairBlock :=
  ⟨.square (13541/41600) (81302778338431497/250000000000000000) (317163402227108727/250000000000000000) (250073457718673987/250000000000000000),
   ⟨(499/1600), (503/1600), (15625000000000001/15625000000000000), (21/50), (41911/250000), (20577842581309053/15625000000000000), (78219139563649/62500000000000000), 3, 510153592, (40831147128209521/250000000000000000), 20, [((499/3200), (-346573590279972143/500000000000000000))]⟩,
   (499/1600), 700, (361365288992657/40000000000000000)⟩

theorem b011_21_check : b011_21.check r 232 = true := by decide +kernel

def b011_21_w : Q5.RestrictedCheck.SlabWit := ⟨26, (85549530419646687313/2000000000000000000000), (21/50), (200000000000000012639713994671/200000000000000000000000000000), (66598611959184639463259689827/50000000000000000000000000000), (462680271786845580103391/200000000000000000000000000000)⟩
theorem b011_21_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((81302778338431497/250000000000000000):ℚ):ℝ)*ℓ + (((317163402227108727/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13541/41600):ℚ)*ℓ)) (Real.exp (((499/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13541/41600) (499/1600) (598/5) b011_21_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13541/41600) (499/1600) (598/5) b011_21_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((81302778338431497/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13541/41600) (499/1600) (598/5) b011_21_w := by decide +kernel
  have ed : ((317163402227108727/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13541/41600) (499/1600) (598/5) b011_21_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_21 (13541/41600) (250073457718673987/250000000000000000) ⟨(81302778338431497/250000000000000000),(317163402227108727/250000000000000000),(11015018689978697/100000000000000000),(2978609343856666589/1000000000000000000),(8237676879742263/1000000000000000000)⟩ ⟨(13541/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_21 (13541/41600) (250073457718673987/250000000000000000) ⟨(81302778338431497/250000000000000000),(317163402227108727/250000000000000000),(118776641832128671/1000000000000000000),(2978609343856666589/1000000000000000000),(2220703440939523/250000000000000000)⟩ ⟨(13541/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0102516932, Lean charge ≤ 0.0102516932. -/
def b011_22 : PairBlock :=
  ⟨.square (13569/41600) (13038357987363717/40000000000000000) (638706940938805467/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(503/1600), (507/1600), (1000000000000000047/1000000000000000000), (21/50), (20643/125000), (328851998020229781/250000000000000000), (1382667326590073/1000000000000000000), 3, 378309196, (163324655279103991/1000000000000000000), 20, [((503/3200), (-346573590279972143/500000000000000000))]⟩,
   (503/1600), 700, (10251693159189619/1000000000000000000)⟩

theorem b011_22_check : b011_22.check r 232 = true := by decide +kernel

def b011_22_w : Q5.RestrictedCheck.SlabWit := ⟨26, (18428175012365797221/500000000000000000000), (21/50), (1000000000000000046865494226579/1000000000000000000000000000000), (33299324354836193245920438657/25000000000000000000000000000), (225215054602251359853781/100000000000000000000000000000)⟩
theorem b011_22_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((13038357987363717/40000000000000000):ℚ):ℝ)*ℓ + (((638706940938805467/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13569/41600):ℚ)*ℓ)) (Real.exp (((503/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13569/41600) (503/1600) (598/5) b011_22_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13569/41600) (503/1600) (598/5) b011_22_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((13038357987363717/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13569/41600) (503/1600) (598/5) b011_22_w := by decide +kernel
  have ed : ((638706940938805467/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13569/41600) (503/1600) (598/5) b011_22_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_22 (13569/41600) (250073457718673987/250000000000000000) ⟨(13038357987363717/40000000000000000),(638706940938805467/500000000000000000),(177229370117733251/1000000000000000000),(2971347951896243883/1000000000000000000),(6594837343753463/500000000000000000)⟩ ⟨(13569/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_22 (13569/41600) (250073457718673987/250000000000000000) ⟨(13038357987363717/40000000000000000),(638706940938805467/500000000000000000),(1194432234359223/6250000000000000),(2971347951896243883/1000000000000000000),(14222629215015283/1000000000000000000)⟩ ⟨(13569/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_22 (13569/41600) (250073457718673987/250000000000000000) ⟨(13038357987363717/40000000000000000),(638706940938805467/500000000000000000),(41215189169981221/200000000000000000),(2971347951896243883/1000000000000000000),(23963249968767/1562500000000000)⟩ ⟨(13569/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_22 (13569/41600) (250073457718673987/250000000000000000) ⟨(13038357987363717/40000000000000000),(638706940938805467/500000000000000000),(222214864080986673/1000000000000000000),(2971347951896243883/1000000000000000000),(4134390600736437/250000000000000000)⟩ ⟨(13569/41600),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_22 (13569/41600) (250073457718673987/250000000000000000) ⟨(13038357987363717/40000000000000000),(638706940938805467/500000000000000000),(239617708000217241/1000000000000000000),(2971347951896243883/1000000000000000000),(3566541613040083/200000000000000000)⟩ ⟨(13569/41600),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_22 (13569/41600) (250073457718673987/250000000000000000) ⟨(13038357987363717/40000000000000000),(638706940938805467/500000000000000000),(258383462441791277/1000000000000000000),(2971347951896243883/1000000000000000000),(769171342644837/40000000000000000)⟩ ⟨(13569/41600),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00774849191, Lean charge ≤ 0.00774849191. -/
def b011_23 : PairBlock :=
  ⟨.square (13489/41600) (324101085347733043/1000000000000000000) (643081662302435273/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(503/1600), (507/1600), (1000000000000000047/1000000000000000000), (21/50), (20643/125000), (328851998020229781/250000000000000000), (1382667326590073/1000000000000000000), 3, 378309196, (163324655279103991/1000000000000000000), 20, [((503/3200), (-346573590279972143/500000000000000000))]⟩,
   (503/1600), 700, (3874245953698793/500000000000000000)⟩

theorem b011_23_check : b011_23.check r 232 = true := by decide +kernel

def b011_23_w : Q5.RestrictedCheck.SlabWit := ⟨26, (77357773371146109759/2500000000000000000000), (21/50), (1000000000000000046865494226579/1000000000000000000000000000000), (166496352589977884785100114043/125000000000000000000000000000), (1215803340705071633295319/500000000000000000000000000000)⟩
theorem b011_23_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324101085347733043/1000000000000000000):ℚ):ℝ)*ℓ + (((643081662302435273/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13489/41600):ℚ)*ℓ)) (Real.exp (((503/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13489/41600) (503/1600) (598/5) b011_23_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13489/41600) (503/1600) (598/5) b011_23_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324101085347733043/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13489/41600) (503/1600) (598/5) b011_23_w := by decide +kernel
  have ed : ((643081662302435273/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13489/41600) (503/1600) (598/5) b011_23_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_23 (13489/41600) (250073457718673987/250000000000000000) ⟨(324101085347733043/1000000000000000000),(643081662302435273/500000000000000000),(11015018689978697/100000000000000000),(746798653056480761/250000000000000000),(129455576453949/15625000000000000)⟩ ⟨(13489/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_23 (13489/41600) (250073457718673987/250000000000000000) ⟨(324101085347733043/1000000000000000000),(643081662302435273/500000000000000000),(118776641832128671/1000000000000000000),(746798653056480761/250000000000000000),(8934012192865557/1000000000000000000)⟩ ⟨(13489/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0090098969, Lean charge ≤ 0.0090098969. -/
def b011_24 : PairBlock :=
  ⟨.square (13517/41600) (162413176343195459/500000000000000000) (258963651321339119/200000000000000000) (250073457718673987/250000000000000000),
   ⟨(507/1600), (511/1600), (200000000000000007/200000000000000000), (21/50), (40661/250000), (164208638336452071/125000000000000000), (763787221182643/500000000000000000), 3, 280538744, (163324745314069869/1000000000000000000), 20, [((507/3200), (-346573590279972143/500000000000000000))]⟩,
   (507/1600), 700, (2252474224532787/250000000000000000)⟩

theorem b011_24_check : b011_24.check r 232 = true := by decide +kernel

def b011_24_w : Q5.RestrictedCheck.SlabWit := ⟨26, (62739724677906344717/2500000000000000000000), (21/50), (500000000000000017376774110771/500000000000000000000000000000), (6659857966427811572535761031/5000000000000000000000000000), (47344524062809154746323/20000000000000000000000000000)⟩
theorem b011_24_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((162413176343195459/500000000000000000):ℚ):ℝ)*ℓ + (((258963651321339119/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13517/41600):ℚ)*ℓ)) (Real.exp (((507/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13517/41600) (507/1600) (598/5) b011_24_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13517/41600) (507/1600) (598/5) b011_24_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((162413176343195459/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13517/41600) (507/1600) (598/5) b011_24_w := by decide +kernel
  have ed : ((258963651321339119/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13517/41600) (507/1600) (598/5) b011_24_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_24 (13517/41600) (250073457718673987/250000000000000000) ⟨(162413176343195459/500000000000000000),(258963651321339119/200000000000000000),(177229370117733251/1000000000000000000),(745024881847543347/250000000000000000),(13267364226337943/1000000000000000000)⟩ ⟨(13517/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_24 (13517/41600) (250073457718673987/250000000000000000) ⟨(162413176343195459/500000000000000000),(258963651321339119/200000000000000000),(1194432234359223/6250000000000000),(745024881847543347/250000000000000000),(14306403040439929/1000000000000000000)⟩ ⟨(13517/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_24 (13517/41600) (250073457718673987/250000000000000000) ⟨(162413176343195459/500000000000000000),(258963651321339119/200000000000000000),(41215189169981221/200000000000000000),(745024881847543347/250000000000000000),(7713407292655699/500000000000000000)⟩ ⟨(13517/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_24 (13517/41600) (250073457718673987/250000000000000000) ⟨(162413176343195459/500000000000000000),(258963651321339119/200000000000000000),(222214864080986673/1000000000000000000),(745024881847543347/250000000000000000),(259921431221281/15625000000000000)⟩ ⟨(13517/41600),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_24 (13517/41600) (250073457718673987/250000000000000000) ⟨(162413176343195459/500000000000000000),(258963651321339119/200000000000000000),(239617708000217241/1000000000000000000),(745024881847543347/250000000000000000),(448443647490157/25000000000000000)⟩ ⟨(13517/41600),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_24 (13517/41600) (250073457718673987/250000000000000000) ⟨(162413176343195459/500000000000000000),(258963651321339119/200000000000000000),(258383462441791277/1000000000000000000),(745024881847543347/250000000000000000),(1208909217473483/62500000000000000)⟩ ⟨(13517/41600),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00657155787, Lean charge ≤ 0.00657155787. -/
def b011_25 : PairBlock :=
  ⟨.square (13437/41600) (322945849828613041/1000000000000000000) (651800678439929227/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(507/1600), (511/1600), (200000000000000007/200000000000000000), (21/50), (40661/250000), (164208638336452071/125000000000000000), (763787221182643/500000000000000000), 3, 280538744, (163324745314069869/1000000000000000000), 20, [((507/3200), (-346573590279972143/500000000000000000))]⟩,
   (507/1600), 700, (6571557867295801/1000000000000000000)⟩

theorem b011_25_check : b011_25.check r 232 = true := by decide +kernel

def b011_25_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2993723947303837397/156250000000000000000), (21/50), (500000000000000017376774110771/500000000000000000000000000000), (33299233244456664138184663167/25000000000000000000000000000), (255585181111953938445611/100000000000000000000000000000)⟩
theorem b011_25_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((322945849828613041/1000000000000000000):ℚ):ℝ)*ℓ + (((651800678439929227/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13437/41600):ℚ)*ℓ)) (Real.exp (((507/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13437/41600) (507/1600) (598/5) b011_25_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13437/41600) (507/1600) (598/5) b011_25_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((322945849828613041/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13437/41600) (507/1600) (598/5) b011_25_w := by decide +kernel
  have ed : ((651800678439929227/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13437/41600) (507/1600) (598/5) b011_25_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_25 (13437/41600) (250073457718673987/250000000000000000) ⟨(322945849828613041/1000000000000000000),(651800678439929227/500000000000000000),(11015018689978697/100000000000000000),(1498120320447071733/500000000000000000),(8335335496263927/1000000000000000000)⟩ ⟨(13437/41600),0,(95723761267069551/125000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_25 (13437/41600) (250073457718673987/250000000000000000) ⟨(322945849828613041/1000000000000000000),(651800678439929227/500000000000000000),(118776641832128671/1000000000000000000),(1498120320447071733/500000000000000000),(898812055299639/100000000000000000)⟩ ⟨(13437/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00788004346, Lean charge ≤ 0.00788004346. -/
def b011_26 : PairBlock :=
  ⟨.square (2693/8320) (323648995479259197/1000000000000000000) (1312152330237602173/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(511/1600), (103/320), (500000000000000013/500000000000000000), (21/50), (10009/62500), (163968497701407567/125000000000000000), (843834099530811/500000000000000000), 3, 208036145, (32664973345422841/200000000000000000), 20, [((511/3200), (-346573590279972143/500000000000000000))]⟩,
   (511/1600), 700, (7880043463389697/1000000000000000000)⟩

theorem b011_26_check : b011_26.check r 232 = true := by decide +kernel

def b011_26_w : Q5.RestrictedCheck.SlabWit := ⟨26, (16728596275641004563/1250000000000000000000), (21/50), (500000000000000012885910347469/500000000000000000000000000000), (66598507090947344129650047501/50000000000000000000000000000), (497636350885290116650833/200000000000000000000000000000)⟩
theorem b011_26_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((323648995479259197/1000000000000000000):ℚ):ℝ)*ℓ + (((1312152330237602173/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2693/8320):ℚ)*ℓ)) (Real.exp (((511/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2693/8320) (511/1600) (598/5) b011_26_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2693/8320) (511/1600) (598/5) b011_26_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((323648995479259197/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2693/8320) (511/1600) (598/5) b011_26_w := by decide +kernel
  have ed : ((1312152330237602173/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2693/8320) (511/1600) (598/5) b011_26_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_26 (2693/8320) (250073457718673987/250000000000000000) ⟨(323648995479259197/1000000000000000000),(1312152330237602173/1000000000000000000),(177229370117733251/1000000000000000000),(2989307935489686591/1000000000000000000),(13349359697937909/1000000000000000000)⟩ ⟨(2693/8320),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_26 (2693/8320) (250073457718673987/250000000000000000) ⟨(323648995479259197/1000000000000000000),(1312152330237602173/1000000000000000000),(1194432234359223/6250000000000000),(2989307935489686591/1000000000000000000),(3598705004860257/250000000000000000)⟩ ⟨(2693/8320),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_26 (2693/8320) (250073457718673987/250000000000000000) ⟨(323648995479259197/1000000000000000000),(1312152330237602173/1000000000000000000),(41215189169981221/200000000000000000),(2989307935489686591/1000000000000000000),(15522155974575193/1000000000000000000)⟩ ⟨(2693/8320),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_26 (2693/8320) (250073457718673987/250000000000000000) ⟨(323648995479259197/1000000000000000000),(1312152330237602173/1000000000000000000),(222214864080986673/1000000000000000000),(2989307935489686591/1000000000000000000),(16737779685584169/1000000000000000000)⟩ ⟨(2693/8320),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_26 (2693/8320) (250073457718673987/250000000000000000) ⟨(323648995479259197/1000000000000000000),(1312152330237602173/1000000000000000000),(239617708000217241/1000000000000000000),(2989307935489686591/1000000000000000000),(902430272128551/50000000000000000)⟩ ⟨(2693/8320),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_26 (2693/8320) (250073457718673987/250000000000000000) ⟨(323648995479259197/1000000000000000000),(1312152330237602173/1000000000000000000),(258383462441791277/1000000000000000000),(2989307935489686591/1000000000000000000),(19462089030970243/1000000000000000000)⟩ ⟨(2693/8320),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_26 (2693/8320) (250073457718673987/250000000000000000) ⟨(323648995479259197/1000000000000000000),(1312152330237602173/1000000000000000000),(6965471606896853/25000000000000000),(2989307935489686591/1000000000000000000),(5246567534741567/250000000000000000)⟩ ⟨(2693/8320),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00549321595, Lean charge ≤ 0.00549321595. -/
def b011_27 : PairBlock :=
  ⟨.square (2677/8320) (12869837807460537/40000000000000000) (20640146000397027/15625000000000000) (250073457718673987/250000000000000000),
   ⟨(511/1600), (103/320), (500000000000000013/500000000000000000), (21/50), (10009/62500), (163968497701407567/125000000000000000), (843834099530811/500000000000000000), 3, 208036145, (32664973345422841/200000000000000000), 20, [((511/3200), (-346573590279972143/500000000000000000))]⟩,
   (511/1600), 700, (5493215952244553/1000000000000000000)⟩

theorem b011_27_check : b011_27.check r 232 = true := by decide +kernel

def b011_27_w : Q5.RestrictedCheck.SlabWit := ⟨26, (37119138646335099051/5000000000000000000000), (21/50), (500000000000000012885910347469/500000000000000000000000000000), (332991940663927669309410450963/250000000000000000000000000000), (2686445357443563529849679/1000000000000000000000000000000)⟩
theorem b011_27_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12869837807460537/40000000000000000):ℚ):ℝ)*ℓ + (((20640146000397027/15625000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2677/8320):ℚ)*ℓ)) (Real.exp (((511/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2677/8320) (511/1600) (598/5) b011_27_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2677/8320) (511/1600) (598/5) b011_27_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((12869837807460537/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2677/8320) (511/1600) (598/5) b011_27_w := by decide +kernel
  have ed : ((20640146000397027/15625000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2677/8320) (511/1600) (598/5) b011_27_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_27 (2677/8320) (250073457718673987/250000000000000000) ⟨(12869837807460537/40000000000000000),(20640146000397027/15625000000000000),(118776641832128671/1000000000000000000),(60115007566715321/20000000000000000),(9045181490725591/1000000000000000000)⟩ ⟨(2677/8320),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00684792403, Lean charge ≤ 0.00684792403. -/
def b011_28 : PairBlock :=
  ⟨.square (13413/41600) (40303425746477753/125000000000000000) (265883541134509739/200000000000000000) (250073457718673987/250000000000000000),
   ⟨(103/320), (519/1600), (50000000000000001/50000000000000000), (21/50), (39411/250000), (163703189706047589/125000000000000000), (932270097984137/500000000000000000), 3, 154271161, (20415628806727259/125000000000000000), 20, [((103/640), (-346573590279972143/500000000000000000))]⟩,
   (103/320), 700, (6847924026232983/1000000000000000000)⟩

theorem b011_28_check : b011_28.check r 232 = true := by decide +kernel

def b011_28_w : Q5.RestrictedCheck.SlabWit := ⟨26, (17162262168721318907/10000000000000000000000), (21/50), (1000000000000000019111336134603/1000000000000000000000000000000), (166496077023542460330703423377/125000000000000000000000000000), (1307658819179889765525541/500000000000000000000000000000)⟩
theorem b011_28_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((40303425746477753/125000000000000000):ℚ):ℝ)*ℓ + (((265883541134509739/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13413/41600):ℚ)*ℓ)) (Real.exp (((103/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13413/41600) (103/320) (598/5) b011_28_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13413/41600) (103/320) (598/5) b011_28_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((40303425746477753/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13413/41600) (103/320) (598/5) b011_28_w := by decide +kernel
  have ed : ((265883541134509739/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13413/41600) (103/320) (598/5) b011_28_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_28 (13413/41600) (250073457718673987/250000000000000000) ⟨(40303425746477753/125000000000000000),(265883541134509739/200000000000000000),(177229370117733251/1000000000000000000),(749744078448821159/250000000000000000),(13435726718716611/1000000000000000000)⟩ ⟨(13413/41600),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_28 (13413/41600) (250073457718673987/250000000000000000) ⟨(40303425746477753/125000000000000000),(265883541134509739/200000000000000000),(1194432234359223/6250000000000000),(749744078448821159/250000000000000000),(14487950907203143/1000000000000000000)⟩ ⟨(13413/41600),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_28 (13413/41600) (250073457718673987/250000000000000000) ⟨(40303425746477753/125000000000000000),(265883541134509739/200000000000000000),(41215189169981221/200000000000000000),(749744078448821159/250000000000000000),(7811290222103379/500000000000000000)⟩ ⟨(13413/41600),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_28 (13413/41600) (250073457718673987/250000000000000000) ⟨(40303425746477753/125000000000000000),(265883541134509739/200000000000000000),(222214864080986673/1000000000000000000),(749744078448821159/250000000000000000),(16846068936799529/1000000000000000000)⟩ ⟨(13413/41600),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_28 (13413/41600) (250073457718673987/250000000000000000) ⟨(40303425746477753/125000000000000000),(265883541134509739/200000000000000000),(239617708000217241/1000000000000000000),(749744078448821159/250000000000000000),(3633075081762673/200000000000000000)⟩ ⟨(13413/41600),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_28 (13413/41600) (250073457718673987/250000000000000000) ⟨(40303425746477753/125000000000000000),(265883541134509739/200000000000000000),(258383462441791277/1000000000000000000),(749744078448821159/250000000000000000),(4897000970687767/250000000000000000)⟩ ⟨(13413/41600),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_28 (13413/41600) (250073457718673987/250000000000000000) ⟨(40303425746477753/125000000000000000),(265883541134509739/200000000000000000),(6965471606896853/25000000000000000),(749744078448821159/250000000000000000),(21122046061570223/1000000000000000000)⟩ ⟨(13413/41600),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00463185027, Lean charge ≤ 0.00463185027. -/
def b011_29 : PairBlock :=
  ⟨.square (13333/41600) (80126201923076923/250000000000000000) (1331966115459618753/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(103/320), (519/1600), (50000000000000001/50000000000000000), (21/50), (158329/1000000), (40944633353911707/31250000000000000), (226788882029431/125000000000000000), 3, 167442137, (163324980621390409/1000000000000000000), 20, [((103/640), (-346573590279972143/500000000000000000))]⟩,
   (13333/41600), 700, (4631850270454659/1000000000000000000)⟩

theorem b011_29_check : b011_29.check r 232 = true := by decide +kernel

theorem b011_29_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80126201923076923/250000000000000000):ℚ):ℝ)*ℓ + (((1331966115459618753/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13333/41600):ℚ)*ℓ)) (Real.exp (((13333/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (13333/41600) (598/5) (332991528864904688485004324919/250000000000000000000000000000) (2823711698437171665225027/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (13333/41600) (598/5) (332991528864904688485004324919/250000000000000000000000000000) (2823711698437171665225027/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_29 (13333/41600) (250073457718673987/250000000000000000) ⟨(80126201923076923/250000000000000000),(1331966115459618753/1000000000000000000),(118776641832128671/1000000000000000000),(1508087992581285503/500000000000000000),(9107976094386019/1000000000000000000)⟩ ⟨(13333/41600),0,(397605742610009791/500000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00638613852, Lean charge ≤ 0.00638613852. -/
def b011_30 : PairBlock :=
  ⟨.square (5159159633333333333333342267/16041514666666666666666694400) (64322599711282459/200000000000000000) (1331967579887102693/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(519/1600), (163002386059/500000000000), (200000000000000003/200000000000000000), (21/50), (981/6250), (523602799015989/400000000000000), (3065733661337/1600000000000000), 3, 142153213, (81662542229242633/500000000000000000), 20, [((519/3200), (-346573590279972143/500000000000000000))]⟩,
   (5159159633333333333333342267/16041514666666666666666694400), 700, (6386138520858547/1000000000000000000)⟩

theorem b011_30_check : b011_30.check r 232 = true := by decide +kernel

theorem b011_30_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64322599711282459/200000000000000000):ℚ):ℝ)*ℓ + (((1331967579887102693/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5159159633333333333333342267/16041514666666666666666694400):ℚ)*ℓ)) (Real.exp (((5159159633333333333333342267/16041514666666666666666694400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (5159159633333333333333342267/16041514666666666666666694400) (598/5) (332991894971775673434030335403/250000000000000000000000000000) (2701676074775521989888199/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (5159159633333333333333342267/16041514666666666666666694400) (598/5) (332991894971775673434030335403/250000000000000000000000000000) (2701676074775521989888199/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_30 (5159159633333333333333342267/16041514666666666666666694400) (250073457718673987/250000000000000000) ⟨(64322599711282459/200000000000000000),(1331967579887102693/1000000000000000000),(218637116547599979/1000000000000000000),(46970748384369261/15625000000000000),(16653944782253953/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(1078894721555141089/1000000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_30 (5159159633333333333333342267/16041514666666666666666694400) (250073457718673987/250000000000000000) ⟨(64322599711282459/200000000000000000),(1331967579887102693/1000000000000000000),(23575976777061537/100000000000000000),(46970748384369261/15625000000000000),(17958204976024889/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(560172745099713203/500000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_30 (5159159633333333333333342267/16041514666666666666666694400) (250073457718673987/250000000000000000) ⟨(64322599711282459/200000000000000000),(1331967579887102693/1000000000000000000),(254223386115474413/1000000000000000000),(46970748384369261/15625000000000000),(9682304408279603/500000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(1163388783291996599/1000000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_30 (5159159633333333333333342267/16041514666666666666666694400) (250073457718673987/250000000000000000) ⟨(64322599711282459/200000000000000000),(1331967579887102693/1000000000000000000),(17133311871647319/62500000000000000),(46970748384369261/15625000000000000),(20881155723469609/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(604042892540544801/500000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_30 (5159159633333333333333342267/16041514666666666666666694400) (250073457718673987/250000000000000000) ⟨(64322599711282459/200000000000000000),(1331967579887102693/1000000000000000000),(147800911090837013/500000000000000000),(46970748384369261/15625000000000000),(5629117898510461/250000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(627250015246486553/500000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_30 (5159159633333333333333342267/16041514666666666666666694400) (250073457718673987/250000000000000000) ⟨(64322599711282459/200000000000000000),(1331967579887102693/1000000000000000000),(300439009512329507/1000000000000000000),(46970748384369261/15625000000000000),(22884928020737429/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00576360985, Lean charge ≤ 0.00576360985. -/
def b012_31 : PairBlock :=
  ⟨.square (26657/83200) (64079326923076923/200000000000000000) (1331965969016998417/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(326004772117/1000000000000), (1051/3200), (250000000000000003/250000000000000000), (21/50), (2443/15625), (327110715571974009/250000000000000000), (1963094809341997/1000000000000000000), 3, 132183173, (40831284078881547/250000000000000000), 20, [((326004772117/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (26657/83200), 700, (5763609846152937/1000000000000000000)⟩

theorem b012_31_check : b012_31.check r 232 = true := by decide +kernel

theorem b012_31_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331965969016998417/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26657/83200):ℚ)*ℓ)) (Real.exp (((26657/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26657/83200) (598/5) (20811968265890600267253631881/15625000000000000000000000000) (177244703133244248789373/62500000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26657/83200) (598/5) (20811968265890600267253631881/15625000000000000000000000000) (177244703133244248789373/62500000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_0 :=
  LocalHeight.absolute pe context job12 s12_0 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(177229370117733251/1000000000000000000),(3017160402227713921/1000000000000000000),(2719818293048649/200000000000000000)⟩ ⟨(26657/83200),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_1 := job12.block.steps[1]'(by decide +kernel)
theorem s12_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_1 :=
  LocalHeight.absolute pe context job12 s12_1 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(1194432234359223/6250000000000000),(3017160402227713921/1000000000000000000),(916506851730929/62500000000000000)⟩ ⟨(26657/83200),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_2 := job12.block.steps[2]'(by decide +kernel)
theorem s12_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_2 :=
  LocalHeight.absolute pe context job12 s12_2 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(41215189169981221/200000000000000000),(3017160402227713921/1000000000000000000),(3162507020746873/200000000000000000)⟩ ⟨(26657/83200),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_3 := job12.block.steps[3]'(by decide +kernel)
theorem s12_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_3 :=
  LocalHeight.absolute pe context job12 s12_3 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(222214864080986673/1000000000000000000),(3017160402227713921/1000000000000000000),(17050899969719893/1000000000000000000)⟩ ⟨(26657/83200),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_4 := job12.block.steps[4]'(by decide +kernel)
theorem s12_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_4 :=
  LocalHeight.absolute pe context job12 s12_4 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(239617708000217241/1000000000000000000),(3017160402227713921/1000000000000000000),(18386247864122237/1000000000000000000)⟩ ⟨(26657/83200),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_5 := job12.block.steps[5]'(by decide +kernel)
theorem s12_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_5 :=
  LocalHeight.absolute pe context job12 s12_5 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(258383462441791277/1000000000000000000),(3017160402227713921/1000000000000000000),(9913087025355793/500000000000000000)⟩ ⟨(26657/83200),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_6 := job12.block.steps[6]'(by decide +kernel)
theorem s12_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_6 :=
  LocalHeight.absolute pe context job12 s12_6 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(6965471606896853/25000000000000000),(3017160402227713921/1000000000000000000),(10689434309654213/500000000000000000)⟩ ⟨(26657/83200),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_7 := job12.block.steps[7]'(by decide +kernel)
theorem s12_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_7 :=
  LocalHeight.absolute pe context job12 s12_7 b012_31 (26657/83200) (250073457718673987/250000000000000000) ⟨(64079326923076923/200000000000000000),(1331965969016998417/1000000000000000000),(300439009512329507/1000000000000000000),(3017160402227713921/1000000000000000000),(4610632613963623/200000000000000000)⟩ ⟨(26657/83200),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_8 := job12.block.steps[8]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00512985998, Lean charge ≤ 0.00512985998. -/
def b012_32 : PairBlock :=
  ⟨.square (26553/83200) (63829326923076923/200000000000000000) (665982115086661891/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(1051/3200), (1059/3200), (1000000000000000009/1000000000000000000), (21/50), (155727/1000000), (326962130803607661/250000000000000000), (2012623065464113/1000000000000000000), 3, 122662740, (40831298425567981/250000000000000000), 20, [((1051/6400), (-346573590279972143/500000000000000000))]⟩,
   (26553/83200), 700, (5129859981232991/1000000000000000000)⟩

theorem b012_32_check : b012_32.check r 232 = true := by decide +kernel

theorem b012_32_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((665982115086661891/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26553/83200):ℚ)*ℓ)) (Real.exp (((26553/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26553/83200) (598/5) (66598211508666189111578132913/50000000000000000000000000000) (596163777936962807289029/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26553/83200) (598/5) (66598211508666189111578132913/50000000000000000000000000000) (596163777936962807289029/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_8 :=
  LocalHeight.absolute pe context job12 s12_8 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(177229370117733251/1000000000000000000),(3028582683619024217/1000000000000000000),(548088898189069/40000000000000000)⟩ ⟨(26553/83200),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_9 := job12.block.steps[9]'(by decide +kernel)
theorem s12_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_9 :=
  LocalHeight.absolute pe context job12 s12_9 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(1194432234359223/6250000000000000),(3028582683619024217/1000000000000000000),(2955063472184403/200000000000000000)⟩ ⟨(26553/83200),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_10 := job12.block.steps[10]'(by decide +kernel)
theorem s12_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_10 :=
  LocalHeight.absolute pe context job12 s12_10 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(41215189169981221/200000000000000000),(3028582683619024217/1000000000000000000),(199155651425597/12500000000000000)⟩ ⟨(26553/83200),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_11 := job12.block.steps[11]'(by decide +kernel)
theorem s12_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_11 :=
  LocalHeight.absolute pe context job12 s12_11 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(222214864080986673/1000000000000000000),(3028582683619024217/1000000000000000000),(17180208327558017/1000000000000000000)⟩ ⟨(26553/83200),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_12 := job12.block.steps[12]'(by decide +kernel)
theorem s12_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_12 :=
  LocalHeight.absolute pe context job12 s12_12 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(239617708000217241/1000000000000000000),(3028582683619024217/1000000000000000000),(9262841528268253/500000000000000000)⟩ ⟨(26553/83200),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_13 := job12.block.steps[13]'(by decide +kernel)
theorem s12_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_13 :=
  LocalHeight.absolute pe context job12 s12_13 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(258383462441791277/1000000000000000000),(3028582683619024217/1000000000000000000),(19976529164709269/1000000000000000000)⟩ ⟨(26553/83200),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_14 := job12.block.steps[14]'(by decide +kernel)
theorem s12_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_14 :=
  LocalHeight.absolute pe context job12 s12_14 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(6965471606896853/25000000000000000),(3028582683619024217/1000000000000000000),(10770499426407847/500000000000000000)⟩ ⟨(26553/83200),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_15 := job12.block.steps[15]'(by decide +kernel)
theorem s12_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_15 :=
  LocalHeight.absolute pe context job12 s12_15 b012_32 (26553/83200) (250073457718673987/250000000000000000) ⟨(63829326923076923/200000000000000000),(665982115086661891/500000000000000000),(300439009512329507/1000000000000000000),(3028582683619024217/1000000000000000000),(725874706122529/31250000000000000)⟩ ⟨(26553/83200),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_16 := job12.block.steps[16]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00448601496, Lean charge ≤ 0.00448601496. -/
def b012_33 : PairBlock :=
  ⟨.square (26449/83200) (63579326923076923/200000000000000000) (26639248049637363/20000000000000000) (250073457718673987/250000000000000000),
   ⟨(1059/3200), (1067/3200), (1000000000000000007/1000000000000000000), (21/50), (77551/500000), (326809797288910533/250000000000000000), (2063400903696489/1000000000000000000), 3, 113828011, (163325255543087161/1000000000000000000), 20, [((1059/6400), (-346573590279972143/500000000000000000))]⟩,
   (26449/83200), 700, (280375934936007/62500000000000000)⟩

theorem b012_33_check : b012_33.check r 232 = true := by decide +kernel

theorem b012_33_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63579326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((26639248049637363/20000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26449/83200):ℚ)*ℓ)) (Real.exp (((26449/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26449/83200) (598/5) (41623825077558379716675645351/31250000000000000000000000000) (391640813873427774784883/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26449/83200) (598/5) (41623825077558379716675645351/31250000000000000000000000000) (391640813873427774784883/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_16 :=
  LocalHeight.absolute pe context job12 s12_16 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(177229370117733251/1000000000000000000),(608018356955455797/200000000000000000),(13806531137233959/1000000000000000000)⟩ ⟨(26449/83200),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_17 := job12.block.steps[17]'(by decide +kernel)
theorem s12_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_17 :=
  LocalHeight.absolute pe context job12 s12_17 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(1194432234359223/6250000000000000),(608018356955455797/200000000000000000),(7443897509331151/500000000000000000)⟩ ⟨(26449/83200),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_18 := job12.block.steps[18]'(by decide +kernel)
theorem s12_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_18 :=
  LocalHeight.absolute pe context job12 s12_18 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(41215189169981221/200000000000000000),(608018356955455797/200000000000000000),(16053738503508809/1000000000000000000)⟩ ⟨(26449/83200),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_19 := job12.block.steps[19]'(by decide +kernel)
theorem s12_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_19 :=
  LocalHeight.absolute pe context job12 s12_19 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(222214864080986673/1000000000000000000),(608018356955455797/200000000000000000),(8655496654003439/500000000000000000)⟩ ⟨(26449/83200),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_20 := job12.block.steps[20]'(by decide +kernel)
theorem s12_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_20 :=
  LocalHeight.absolute pe context job12 s12_20 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(239617708000217241/1000000000000000000),(608018356955455797/200000000000000000),(9333355256919159/500000000000000000)⟩ ⟨(26449/83200),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_21 := job12.block.steps[21]'(by decide +kernel)
theorem s12_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_21 :=
  LocalHeight.absolute pe context job12 s12_21 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(258383462441791277/1000000000000000000),(608018356955455797/200000000000000000),(100643006212207/5000000000000000)⟩ ⟨(26449/83200),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_22 := job12.block.steps[22]'(by decide +kernel)
theorem s12_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_22 :=
  LocalHeight.absolute pe context job12 s12_22 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(6965471606896853/25000000000000000),(608018356955455797/200000000000000000),(21704980514743241/1000000000000000000)⟩ ⟨(26449/83200),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_23 := job12.block.steps[23]'(by decide +kernel)
theorem s12_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_23 :=
  LocalHeight.absolute pe context job12 s12_23 b012_33 (26449/83200) (250073457718673987/250000000000000000) ⟨(63579326923076923/200000000000000000),(26639248049637363/20000000000000000),(300439009512329507/1000000000000000000),(608018356955455797/200000000000000000),(23404814545784267/1000000000000000000)⟩ ⟨(26449/83200),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_24 := job12.block.steps[24]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00384457204, Lean charge ≤ 0.00384457204. -/
def b012_34 : PairBlock :=
  ⟨.square (5269/16640) (63329326923076923/200000000000000000) (1331960481402874267/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(1067/3200), (43/128), (200000000000000001/200000000000000000), (21/50), (154477/1000000), (326653620448207959/250000000000000000), (2115459850597347/1000000000000000000), 3, 105629600, (16332532218366319/100000000000000000), 20, [((1067/6400), (-346573590279972143/500000000000000000))]⟩,
   (5269/16640), 700, (1922286017957499/500000000000000000)⟩

theorem b012_34_check : b012_34.check r 232 = true := by decide +kernel

theorem b012_34_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63329326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331960481402874267/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5269/16640):ℚ)*ℓ)) (Real.exp (((5269/16640):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (5269/16640) (598/5) (41623765043839820868020509017/31250000000000000000000000000) (411652053393043993163661/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (5269/16640) (598/5) (41623765043839820868020509017/31250000000000000000000000000) (411652053393043993163661/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_24 :=
  LocalHeight.absolute pe context job12 s12_24 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(177229370117733251/1000000000000000000),(76292217492336179/25000000000000000),(2782407103220289/200000000000000000)⟩ ⟨(5269/16640),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_25 := job12.block.steps[25]'(by decide +kernel)
theorem s12_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_25 :=
  LocalHeight.absolute pe context job12 s12_25 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(1194432234359223/6250000000000000),(76292217492336179/25000000000000000),(15001562014190559/1000000000000000000)⟩ ⟨(5269/16640),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_26 := job12.block.steps[26]'(by decide +kernel)
theorem s12_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_26 :=
  LocalHeight.absolute pe context job12 s12_26 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(41215189169981221/200000000000000000),(76292217492336179/25000000000000000),(4044103801437637/250000000000000000)⟩ ⟨(5269/16640),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_27 := job12.block.steps[27]'(by decide +kernel)
theorem s12_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_27 :=
  LocalHeight.absolute pe context job12 s12_27 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(222214864080986673/1000000000000000000),(76292217492336179/25000000000000000),(8721638742062583/500000000000000000)⟩ ⟨(5269/16640),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_28 := job12.block.steps[28]'(by decide +kernel)
theorem s12_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_28 :=
  LocalHeight.absolute pe context job12 s12_28 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(239617708000217241/1000000000000000000),(76292217492336179/25000000000000000),(752374183076171/40000000000000000)⟩ ⟨(5269/16640),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_29 := job12.block.steps[29]'(by decide +kernel)
theorem s12_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_29 :=
  LocalHeight.absolute pe context job12 s12_29 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(258383462441791277/1000000000000000000),(76292217492336179/25000000000000000),(5070604132762461/250000000000000000)⟩ ⟨(5269/16640),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_30 := job12.block.steps[30]'(by decide +kernel)
theorem s12_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_30 :=
  LocalHeight.absolute pe context job12 s12_30 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(6965471606896853/25000000000000000),(76292217492336179/25000000000000000),(21870841907788103/1000000000000000000)⟩ ⟨(5269/16640),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_31 := job12.block.steps[31]'(by decide +kernel)
theorem s12_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_31 :=
  LocalHeight.absolute pe context job12 s12_31 b012_34 (5269/16640) (250073457718673987/250000000000000000) ⟨(63329326923076923/200000000000000000),(1331960481402874267/1000000000000000000),(300439009512329507/1000000000000000000),(76292217492336179/25000000000000000),(471673308772839/20000000000000000)⟩ ⟨(5269/16640),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_32 := job12.block.steps[32]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.0031966902, Lean charge ≤ 0.0031966902. -/
def b012_35 : PairBlock :=
  ⟨.square (26241/83200) (63079326923076923/200000000000000000) (665979231082310949/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(43/128), (1083/3200), (250000000000000001/250000000000000000), (21/50), (38463/250000), (163246751657805117/125000000000000000), (1084416114064961/500000000000000000), 3, 98021676, (163325393996536681/1000000000000000000), 20, [((43/256), (-346573590279972143/500000000000000000))]⟩,
   (26241/83200), 700, (127867607857753/40000000000000000)⟩

theorem b012_35_check : b012_35.check r 232 = true := by decide +kernel

theorem b012_35_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((665979231082310949/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26241/83200):ℚ)*ℓ)) (Real.exp (((26241/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26241/83200) (598/5) (166494807770577737317887296127/125000000000000000000000000000) (1730743140754227370901291/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26241/83200) (598/5) (166494807770577737317887296127/125000000000000000000000000000) (1730743140754227370901291/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_32 :=
  LocalHeight.absolute pe context job12 s12_32 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(177229370117733251/1000000000000000000),(3063374437608140153/1000000000000000000),(7009376970099171/500000000000000000)⟩ ⟨(26241/83200),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_33 := job12.block.steps[33]'(by decide +kernel)
theorem s12_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_33 :=
  LocalHeight.absolute pe context job12 s12_33 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(1194432234359223/6250000000000000),(3063374437608140153/1000000000000000000),(37791595333437/2500000000000000)⟩ ⟨(26241/83200),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_34 := job12.block.steps[34]'(by decide +kernel)
theorem s12_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_34 :=
  LocalHeight.absolute pe context job12 s12_34 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(41215189169981221/200000000000000000),(3063374437608140153/1000000000000000000),(815025177808949/50000000000000000)⟩ ⟨(26241/83200),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_35 := job12.block.steps[35]'(by decide +kernel)
theorem s12_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_35 :=
  LocalHeight.absolute pe context job12 s12_35 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(222214864080986673/1000000000000000000),(3063374437608140153/1000000000000000000),(17577083862209541/1000000000000000000)⟩ ⟨(26241/83200),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_36 := job12.block.steps[36]'(by decide +kernel)
theorem s12_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_36 :=
  LocalHeight.absolute pe context job12 s12_36 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(239617708000217241/1000000000000000000),(3063374437608140153/1000000000000000000),(379072801075563/20000000000000000)⟩ ⟨(26241/83200),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_37 := job12.block.steps[37]'(by decide +kernel)
theorem s12_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_37 :=
  LocalHeight.absolute pe context job12 s12_37 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(258383462441791277/1000000000000000000),(3063374437608140153/1000000000000000000),(79835944458711/3906250000000000)⟩ ⟨(26241/83200),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_38 := job12.block.steps[38]'(by decide +kernel)
theorem s12_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_38 :=
  LocalHeight.absolute pe context job12 s12_38 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(6965471606896853/25000000000000000),(3063374437608140153/1000000000000000000),(881544475114101/40000000000000000)⟩ ⟨(26241/83200),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_39 := job12.block.steps[39]'(by decide +kernel)
theorem s12_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_39 :=
  LocalHeight.absolute pe context job12 s12_39 b012_35 (26241/83200) (250073457718673987/250000000000000000) ⟨(63079326923076923/200000000000000000),(665979231082310949/500000000000000000),(300439009512329507/1000000000000000000),(3063374437608140153/1000000000000000000),(23764574379474327/1000000000000000000)⟩ ⟨(26241/83200),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_40 := job12.block.steps[40]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00254772477, Lean charge ≤ 0.00254772477. -/
def b012_36 : PairBlock :=
  ⟨.square (26137/83200) (62829326923076923/200000000000000000) (1331956339751575473/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(1083/3200), (1091/3200), (1000000000000000003/1000000000000000000), (21/50), (153227/1000000), (163164673239404589/125000000000000000), (1111775586865137/500000000000000000), 3, 90961709, (40831367845790077/250000000000000000), 20, [((1083/6400), (-346573590279972143/500000000000000000))]⟩,
   (26137/83200), 700, (1273862382834477/500000000000000000)⟩

theorem b012_36_check : b012_36.check r 232 = true := by decide +kernel

theorem b012_36_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((62829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331956339751575473/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26137/83200):ℚ)*ℓ)) (Real.exp (((26137/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26137/83200) (598/5) (166494542468946934158307930191/125000000000000000000000000000) (1819177017688613897356603/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26137/83200) (598/5) (166494542468946934158307930191/125000000000000000000000000000) (1819177017688613897356603/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_40 :=
  LocalHeight.absolute pe context job12 s12_40 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(177229370117733251/1000000000000000000),(9609843822831603/3125000000000000),(2825341022385201/200000000000000000)⟩ ⟨(26137/83200),0,(971370633575043271/1000000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_41 := job12.block.steps[41]'(by decide +kernel)
theorem s12_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_41 :=
  LocalHeight.absolute pe context job12 s12_41 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(1194432234359223/6250000000000000),(9609843822831603/3125000000000000),(15233043543302253/1000000000000000000)⟩ ⟨(26137/83200),0,(252172590822694783/250000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_42 := job12.block.steps[42]'(by decide +kernel)
theorem s12_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_42 :=
  LocalHeight.absolute pe context job12 s12_42 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(41215189169981221/200000000000000000),(9609843822831603/3125000000000000),(16426025301274647/1000000000000000000)⟩ ⟨(26137/83200),0,(523721952171349211/500000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_43 := job12.block.steps[43]'(by decide +kernel)
theorem s12_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_43 :=
  LocalHeight.absolute pe context job12 s12_43 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(222214864080986673/1000000000000000000),(9609843822831603/3125000000000000),(17712435891824669/1000000000000000000)⟩ ⟨(26137/83200),0,(217537268655039083/200000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_44 := job12.block.steps[44]'(by decide +kernel)
theorem s12_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_44 :=
  LocalHeight.absolute pe context job12 s12_44 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(239617708000217241/1000000000000000000),(9609843822831603/3125000000000000),(19099592230486429/1000000000000000000)⟩ ⟨(26137/83200),0,(141184360379873023/125000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_45 := job12.block.steps[45]'(by decide +kernel)
theorem s12_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_45 :=
  LocalHeight.absolute pe context job12 s12_45 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(258383462441791277/1000000000000000000),(9609843822831603/3125000000000000),(20595384259893449/1000000000000000000)⟩ ⟨(26137/83200),0,(293217231075677589/250000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_46 := job12.block.steps[46]'(by decide +kernel)
theorem s12_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_46 :=
  LocalHeight.absolute pe context job12 s12_46 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(6965471606896853/25000000000000000),(9609843822831603/3125000000000000),(22208319826619883/1000000000000000000)⟩ ⟨(26137/83200),0,(237876982400103/195312500000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_47 := job12.block.steps[47]'(by decide +kernel)
theorem s12_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_47 :=
  LocalHeight.absolute pe context job12 s12_47 b012_36 (26137/83200) (250073457718673987/250000000000000000) ⟨(62829326923076923/200000000000000000),(1331956339751575473/1000000000000000000),(300439009512329507/1000000000000000000),(9609843822831603/3125000000000000),(23947573072569097/1000000000000000000)⟩ ⟨(26137/83200),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_48 := job12.block.steps[48]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00124521348, Lean charge ≤ 0.00124521348. -/
def b012_37 : PairBlock :=
  ⟨.square (467420033333333333333334143/1503892000000000000000002600) (155403457606441597/500000000000000000) (1331950121925308221/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(326004772117/1000000000000), (173808469403/500000000000), (250000000000000003/250000000000000000), (21/50), (151557/1000000), (81467528638798077/62500000000000000), (594157120400641/250000000000000000), 3, 74493110, (20415713614662471/125000000000000000), 20, [((326004772117/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (467420033333333333333334143/1503892000000000000000002600), 700, (1245213478624293/1000000000000000000)⟩

theorem b012_37_check : b012_37.check r 232 = true := by decide +kernel

theorem b012_37_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((155403457606441597/500000000000000000):ℚ):ℝ)*ℓ + (((1331950121925308221/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((467420033333333333333334143/1503892000000000000000002600):ℚ)*ℓ)) (Real.exp (((467420033333333333333334143/1503892000000000000000002600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (467420033333333333333334143/1503892000000000000000002600) (598/5) (166493765240663527670954844831/125000000000000000000000000000) (2078253112157443015051723/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (467420033333333333333334143/1503892000000000000000002600) (598/5) (166493765240663527670954844831/125000000000000000000000000000) (2078253112157443015051723/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_48 :=
  LocalHeight.absolute pe context job12 s12_48 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(6465269401730743/100000000000000000),(310706045603173623/100000000000000000),(164401571983087/31250000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(293346182090680769/500000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_49 := job12.block.steps[49]'(by decide +kernel)
theorem s12_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_49 :=
  LocalHeight.absolute pe context job12 s12_49 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(34857997507359583/500000000000000000),(310706045603173623/100000000000000000),(5672855850847203/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(609232885482639861/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_50 := job12.block.steps[50]'(by decide +kernel)
theorem s12_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_50 :=
  LocalHeight.absolute pe context job12 s12_50 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(37587915204208251/500000000000000000),(310706045603173623/100000000000000000),(3058563886842923/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(632639405954100537/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_51 := job12.block.steps[51]'(by decide +kernel)
theorem s12_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_51 :=
  LocalHeight.absolute pe context job12 s12_51 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(81063254944605119/1000000000000000000),(310706045603173623/100000000000000000),(3298096512888693/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(656945196989636039/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_52 := job12.block.steps[52]'(by decide +kernel)
theorem s12_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_52 :=
  LocalHeight.absolute pe context job12 s12_52 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(10926469429259449/125000000000000000),(310706045603173623/100000000000000000),(7112776460299051/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(68218480825878813/100000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_53 := job12.block.steps[53]'(by decide +kernel)
theorem s12_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_53 :=
  LocalHeight.absolute pe context job12 s12_53 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(94257441220291777/1000000000000000000),(310706045603173623/100000000000000000),(3834908164184741/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(708394116817664007/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_54 := job12.block.steps[54]'(by decide +kernel)
theorem s12_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_54 :=
  LocalHeight.absolute pe context job12 s12_54 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(101639249564061973/1000000000000000000),(310706045603173623/100000000000000000),(8270480991391909/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(147122075621335433/200000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_55 := job12.block.steps[55]'(by decide +kernel)
theorem s12_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_55 :=
  LocalHeight.absolute pe context job12 s12_55 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(6849947944561929/62500000000000000),(310706045603173623/100000000000000000),(278693341944719/31250000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(763872278907604133/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_56 := job12.block.steps[56]'(by decide +kernel)
theorem s12_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_56 :=
  LocalHeight.absolute pe context job12 s12_56 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(5909123435769907/50000000000000000),(310706045603173623/100000000000000000),(9616618237725277/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(793219992335233337/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_57 := job12.block.steps[57]'(by decide +kernel)
theorem s12_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_57 :=
  LocalHeight.absolute pe context job12 s12_57 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(127437974937042479/1000000000000000000),(310706045603173623/100000000000000000),(10369747453064201/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(411847617470887217/500000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_58 := job12.block.steps[58]'(by decide +kernel)
theorem s12_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_58 :=
  LocalHeight.absolute pe context job12 s12_58 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(34354582436342101/250000000000000000),(310706045603173623/100000000000000000),(5590929138607831/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(855341326015199647/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_59 := job12.block.steps[59]'(by decide +kernel)
theorem s12_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_59 :=
  LocalHeight.absolute pe context job12 s12_59 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(37045074985175861/250000000000000000),(310706045603173623/100000000000000000),(47099882335637/3906250000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(888203249155807227/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_60 := job12.block.steps[60]'(by decide +kernel)
theorem s12_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_60 :=
  LocalHeight.absolute pe context job12 s12_60 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(3994627450938163/25000000000000000),(310706045603173623/100000000000000000),(6500931587428391/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(230581929054633891/250000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_61 := job12.block.steps[61]'(by decide +kernel)
theorem s12_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_61 :=
  LocalHeight.absolute pe context job12 s12_61 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(43074682608077259/250000000000000000),(310706045603173623/100000000000000000),(2804021834071521/200000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(239440808427979821/250000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_62 := job12.block.steps[62]'(by decide +kernel)
theorem s12_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_62 :=
  LocalHeight.absolute pe context job12 s12_62 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(185792372838256511/1000000000000000000),(310706045603173623/100000000000000000),(1889762437364199/125000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(497280085874035337/500000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_63 := job12.block.steps[63]'(by decide +kernel)
theorem s12_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_63 :=
  LocalHeight.absolute pe context job12 s12_63 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(25042846890296089/125000000000000000),(310706045603173623/100000000000000000),(652083174765241/40000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(103277083564169597/100000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_64 := job12.block.steps[64]'(by decide +kernel)
theorem s12_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_64 :=
  LocalHeight.absolute pe context job12 s12_64 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(108016348923736181/500000000000000000),(310706045603173623/100000000000000000),(17578783085568733/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1072449540259921529/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_65 := job12.block.steps[65]'(by decide +kernel)
theorem s12_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_65 :=
  LocalHeight.absolute pe context job12 s12_65 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(9318055320088549/40000000000000000),(310706045603173623/100000000000000000),(592358511014961/31250000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1113652687228615057/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_66 := job12.block.steps[66]'(by decide +kernel)
theorem s12_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_66 :=
  LocalHeight.absolute pe context job12 s12_66 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(1962461418722301/7812500000000000),(310706045603173623/100000000000000000),(4087995515463879/200000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(144554855638118433/125000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_67 := job12.block.steps[67]'(by decide +kernel)
theorem s12_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_67 :=
  LocalHeight.absolute pe context job12 s12_67 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(270867501009199669/1000000000000000000),(310706045603173623/100000000000000000),(2755092801121137/125000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1200868832630157321/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_68 := job12.block.steps[68]'(by decide +kernel)
theorem s12_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_68 :=
  LocalHeight.absolute pe context job12 s12_68 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(4563759300035809/15625000000000000),(310706045603173623/100000000000000000),(5941717940991969/250000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1247005805180858223/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_69 := job12.block.steps[69]'(by decide +kernel)
theorem s12_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_69 :=
  LocalHeight.absolute pe context job12 s12_69 b012_37 (467420033333333333333334143/1503892000000000000000002600) (250073457718673987/250000000000000000) ⟨(155403457606441597/500000000000000000),(1331950121925308221/1000000000000000000),(300439009512329507/1000000000000000000),(310706045603173623/100000000000000000),(12223501884860979/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.00241519941, Lean charge ≤ 0.00241519941. -/
def b013_38 : PairBlock :=
  ⟨.square (9921677700000000000000017189/32083029333333333333333388800) (30925002738727249/100000000000000000) (266389385600349833/200000000000000000) (250073457718673987/250000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (36733/250000), (324426478991925873/250000000000000000), (2857840336024709/1000000000000000000), 3, 42843615, (163326678107900357/1000000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9921677700000000000000017189/32083029333333333333333388800), 700, (2415199409043727/1000000000000000000)⟩

theorem b013_38_check : b013_38.check r 232 = true := by decide +kernel

theorem b013_38_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((30925002738727249/100000000000000000):ℚ):ℝ)*ℓ + (((266389385600349833/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9921677700000000000000017189/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9921677700000000000000017189/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9921677700000000000000017189/32083029333333333333333388800) (598/5) (332986732000437291400358668929/250000000000000000000000000000) (4422666520902866547110357/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9921677700000000000000017189/32083029333333333333333388800) (598/5) (332986732000437291400358668929/250000000000000000000000000000) (4422666520902866547110357/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_0 :=
  LocalHeight.absolute pe context job13 s13_0 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(148582147338348043/1000000000000000000),(156108184726877749/50000000000000000),(6104029525830487/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(889406784677434787/1000000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_1 := job13.block.steps[1]'(by decide +kernel)
theorem s13_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_1 :=
  LocalHeight.absolute pe context job13 s13_1 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(80109208135577241/500000000000000000),(156108184726877749/50000000000000000),(6582068983522607/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(92357749116599909/100000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_2 := job13.block.steps[2]'(by decide +kernel)
theorem s13_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_2 :=
  LocalHeight.absolute pe context job13 s13_2 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(86382992076369399/500000000000000000),(156108184726877749/50000000000000000),(14195092576311187/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(959061024588249403/1000000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_3 := job13.block.steps[3]'(by decide +kernel)
theorem s13_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_3 :=
  LocalHeight.absolute pe context job13 s13_3 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(18629621971639851/100000000000000000),(156108184726877749/50000000000000000),(15306786798685707/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(497953911654470439/500000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_4 := job13.block.steps[4]'(by decide +kernel)
theorem s13_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_4 :=
  LocalHeight.absolute pe context job13 s13_4 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(200886080965669321/1000000000000000000),(156108184726877749/50000000000000000),(8252771894260689/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(517085131758832983/500000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_5 := job13.block.steps[5]'(by decide +kernel)
theorem s13_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_5 :=
  LocalHeight.absolute pe context job13 s13_5 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(43323710580041607/200000000000000000),(156108184726877749/50000000000000000),(2224772737559367/125000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(214780546735885257/200000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_6 := job13.block.steps[6]'(by decide +kernel)
theorem s13_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_6 :=
  LocalHeight.absolute pe context job13 s13_6 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(116791559761174529/500000000000000000),(156108184726877749/50000000000000000),(9596026735656293/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(557580855922785083/500000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_7 := job13.block.steps[7]'(by decide +kernel)
theorem s13_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_7 :=
  LocalHeight.absolute pe context job13 s13_7 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(7871133525282463/31250000000000000),(156108184726877749/50000000000000000),(20695086638927577/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(579002922967495073/500000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_8 := job13.block.steps[8]'(by decide +kernel)
theorem s13_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_8 :=
  LocalHeight.absolute pe context job13 s13_8 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(16975128846506633/62500000000000000),(156108184726877749/50000000000000000),(22315830436430483/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1202496037099696799/1000000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_9 := job13.block.steps[9]'(by decide +kernel)
theorem s13_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_9 :=
  LocalHeight.absolute pe context job13 s13_9 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(292872683132546301/1000000000000000000),(156108184726877749/50000000000000000),(24063503417800787/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1248695526293269589/1000000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_10 := job13.block.steps[10]'(by decide +kernel)
theorem s13_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_10 :=
  LocalHeight.absolute pe context job13 s13_10 b013_38 (9921677700000000000000017189/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(30925002738727249/100000000000000000),(266389385600349833/200000000000000000),(315809121762972159/1000000000000000000),(156108184726877749/50000000000000000),(6487011522918841/250000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1296669984165238189/1000000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_11 := job13.block.steps[11]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000945061773, Lean charge ≤ 0.000945061773. -/
def b013_39 : PairBlock :=
  ⟨.square (9859979566666666666666683749/32083029333333333333333388800) (307326950464195567/1000000000000000000) (1331942699112290503/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (73947/500000), (324749063016540489/250000000000000000), (2750312327819837/1000000000000000000), 3, 48067767, (163326430182693279/1000000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9859979566666666666666683749/32083029333333333333333388800), 700, (945061773183879/1000000000000000000)⟩

theorem b013_39_check : b013_39.check r 232 = true := by decide +kernel

theorem b013_39_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((307326950464195567/1000000000000000000):ℚ):ℝ)*ℓ + (((1331942699112290503/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9859979566666666666666683749/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9859979566666666666666683749/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9859979566666666666666683749/32083029333333333333333388800) (598/5) (166492837389036312989962902981/125000000000000000000000000000) (2387536987895670012365673/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9859979566666666666666683749/32083029333333333333333388800) (598/5) (166492837389036312989962902981/125000000000000000000000000000) (2387536987895670012365673/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_11 :=
  LocalHeight.absolute pe context job13 s13_11 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(16828879767549783/125000000000000000),(314102324743120291/100000000000000000),(5597892848396913/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(846622332194201417/1000000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_12 := job13.block.steps[12]'(by decide +kernel)
theorem s13_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_12 :=
  LocalHeight.absolute pe context job13 s13_12 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(72587360252226071/500000000000000000),(314102324743120291/100000000000000000),(12072588028808159/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(219787318638627931/250000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_13 := job13.block.steps[13]'(by decide +kernel)
theorem s13_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_13 :=
  LocalHeight.absolute pe context job13 s13_13 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(19568016934147897/125000000000000000),(314102324743120291/100000000000000000),(1627257184762167/125000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(114115736373646817/125000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_14 := job13.block.steps[14]'(by decide +kernel)
theorem s13_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_14 :=
  LocalHeight.absolute pe context job13 s13_14 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(33760790123642481/200000000000000000),(314102324743120291/100000000000000000),(14037571736784969/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(189600038710309159/200000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_15 := job13.block.steps[15]'(by decide +kernel)
theorem s13_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_15 :=
  LocalHeight.absolute pe context job13 s13_15 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(45505974494325907/250000000000000000),(314102324743120291/100000000000000000),(7568464826527431/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(98442203890175913/100000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_16 := job13.block.steps[16]'(by decide +kernel)
theorem s13_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_16 :=
  LocalHeight.absolute pe context job13 s13_16 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(39255834136001701/200000000000000000),(314102324743120291/100000000000000000),(4080596053538113/250000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1022243199175891547/1000000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_17 := job13.block.steps[17]'(by decide +kernel)
theorem s13_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_17 :=
  LocalHeight.absolute pe context job13 s13_17 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(13228178164700253/62500000000000000),(314102324743120291/100000000000000000),(2200084764057861/125000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(530758717788949193/500000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_18 := job13.block.steps[18]'(by decide +kernel)
theorem s13_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_18 :=
  LocalHeight.absolute pe context job13 s13_18 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(45645273942629349/200000000000000000),(314102324743120291/100000000000000000),(18979082096960419/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(551150287399462707/500000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_19 := job13.block.steps[19]'(by decide +kernel)
theorem s13_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_19 :=
  LocalHeight.absolute pe context job13 s13_19 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(246100007045179479/1000000000000000000),(314102324743120291/100000000000000000),(2046543632816653/100000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(286162647093156231/250000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_20 := job13.block.steps[20]'(by decide +kernel)
theorem s13_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_20 :=
  LocalHeight.absolute pe context job13 s13_20 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(26537342526965933/100000000000000000),(314102324743120291/100000000000000000),(22068194971837779/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(594313837539638061/500000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_21 := job13.block.steps[21]'(by decide +kernel)
theorem s13_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_21 :=
  LocalHeight.absolute pe context job13 s13_21 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(71539062193548693/250000000000000000),(314102324743120291/100000000000000000),(23796474285025731/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1234294346515843813/1000000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_22 := job13.block.steps[22]'(by decide +kernel)
theorem s13_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_22 :=
  LocalHeight.absolute pe context job13 s13_22 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(154283343611574823/500000000000000000),(314102324743120291/100000000000000000),(12830052234007729/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(640857757976804841/500000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_23 := job13.block.steps[23]'(by decide +kernel)
theorem s13_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_23 :=
  LocalHeight.absolute pe context job13 s13_23 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(41591525989618409/125000000000000000),(314102324743120291/100000000000000000),(27669685577068877/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1330958590609683567/1000000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_24 := job13.block.steps[24]'(by decide +kernel)
theorem s13_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_24 :=
  LocalHeight.absolute pe context job13 s13_24 b013_39 (9859979566666666666666683749/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(307326950464195567/1000000000000000000),(1331942699112290503/1000000000000000000),(89697565201864057/250000000000000000),(314102324743120291/100000000000000000),(14918323907998211/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(691046783731777439/500000000000000000),(1000000),(5)⟩
    b013_39_check rfl (b013_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_25 := job13.block.steps[25]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000287011289, Lean charge ≤ 0.000287011289. -/
def b013_40 : PairBlock :=
  ⟨.square (9798281433333333333333350309/32083029333333333333333388800) (76350968385279661/250000000000000000) (665969066627972269/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (29771/200000), (162529596525372237/125000000000000000), (1323467824875921/500000000000000000), 3, 53922479, (20415776177449951/125000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9798281433333333333333350309/32083029333333333333333388800), 700, (143505644706411/500000000000000000)⟩

theorem b013_40_check : b013_40.check r 232 = true := by decide +kernel

theorem b013_40_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((76350968385279661/250000000000000000):ℚ):ℝ)*ℓ + (((665969066627972269/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9798281433333333333333350309/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9798281433333333333333350309/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9798281433333333333333350309/32083029333333333333333388800) (598/5) (33298453331398613459295767193/25000000000000000000000000000) (515556200462180234744269/100000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9798281433333333333333350309/32083029333333333333333388800) (598/5) (33298453331398613459295767193/25000000000000000000000000000) (515556200462180234744269/100000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_25 :=
  LocalHeight.absolute pe context job13 s13_25 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(152954116770023073/1000000000000000000),(632022411325420897/200000000000000000),(12874537203882761/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(902397135497730623/1000000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_26 := job13.block.steps[26]'(by decide +kernel)
theorem s13_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_26 :=
  LocalHeight.absolute pe context job13 s13_26 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(20616597274672613/125000000000000000),(632022411325420897/200000000000000000),(13882811616209391/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(187413385370259657/200000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_27 := job13.block.steps[27]'(by decide +kernel)
theorem s13_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_27 :=
  LocalHeight.absolute pe context job13 s13_27 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(35569910635106003/200000000000000000),(632022411325420897/200000000000000000),(3742512358289533/250000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(48653435990474987/50000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_28 := job13.block.steps[28]'(by decide +kernel)
theorem s13_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_28 :=
  LocalHeight.absolute pe context job13 s13_28 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(191777910433803407/1000000000000000000),(632022411325420897/200000000000000000),(16142434704619853/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1010453689421433297/1000000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_29 := job13.block.steps[29]'(by decide +kernel)
theorem s13_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_29 :=
  LocalHeight.absolute pe context job13 s13_29 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(206797072433782437/1000000000000000000),(632022411325420897/200000000000000000),(696265431470771/40000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1049274976864196741/1000000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_30 := job13.block.steps[30]'(by decide +kernel)
theorem s13_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_30 :=
  LocalHeight.absolute pe context job13 s13_30 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(22299246597508633/100000000000000000),(632022411325420897/200000000000000000),(375396865414017/20000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1089587764980857071/1000000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_31 := job13.block.steps[31]'(by decide +kernel)
theorem s13_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_31 :=
  LocalHeight.absolute pe context job13 s13_31 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(15028513005658137/62500000000000000),(632022411325420897/200000000000000000),(4047962176292117/200000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1131449356720563377/1000000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_32 := job13.block.steps[32]'(by decide +kernel)
theorem s13_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_32 :=
  LocalHeight.absolute pe context job13 s13_32 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(259287629994352203/1000000000000000000),(632022411325420897/200000000000000000),(10912449790050759/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(5874596282961511/5000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_33 := job13.block.steps[33]'(by decide +kernel)
theorem s13_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_33 :=
  LocalHeight.absolute pe context job13 s13_33 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(139796921031825487/500000000000000000),(632022411325420897/200000000000000000),(5883531279902229/250000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(2440118510496157/2000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_34 := job13.block.steps[34]'(by decide +kernel)
theorem s13_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_34 :=
  LocalHeight.absolute pe context job13 s13_34 b013_40 (9798281433333333333333350309/32083029333333333333333388800) (250073457718673987/250000000000000000) ⟨(76350968385279661/250000000000000000),(665969066627972269/500000000000000000),(300439009512329507/1000000000000000000),(632022411325420897/200000000000000000),(5057743180956671/200000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b013_40_check rfl (b013_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.00119339907, Lean charge ≤ 0.00119339907. -/
def b014_41 : PairBlock :=
  ⟨.square (14668771233333333333333358751/48124544000000000000000083200) (304808524177046401/1000000000000000000) (1331936647309439211/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (23/160), (323266882610819493/250000000000000000), (3244372463060169/1000000000000000000), 3, 29282481, (163327734554452701/1000000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14668771233333333333333358751/48124544000000000000000083200), 700, (1193399069882533/1000000000000000000)⟩

theorem b014_41_check : b014_41.check r 232 = true := by decide +kernel

theorem b014_41_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((304808524177046401/1000000000000000000):ℚ):ℝ)*ℓ + (((1331936647309439211/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14668771233333333333333358751/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14668771233333333333333358751/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14668771233333333333333358751/48124544000000000000000083200) (598/5) (332984161827359802848942486613/250000000000000000000000000000) (5279390880065717019171129/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14668771233333333333333358751/48124544000000000000000083200) (598/5) (332984161827359802848942486613/250000000000000000000000000000) (5279390880065717019171129/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_0 :=
  LocalHeight.absolute pe context job14 s14_0 b014_41 (14668771233333333333333358751/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(304808524177046401/1000000000000000000),(1331936647309439211/1000000000000000000),(14137876532099541/62500000000000000),(63321374576266589/20000000000000000),(19112162875225849/1000000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(1097410740564328649/1000000000000000000),(1000000),(5)⟩
    b014_41_check rfl (b014_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_1 := job14.block.steps[1]'(by decide +kernel)
theorem s14_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_1 :=
  LocalHeight.absolute pe context job14 s14_1 b014_41 (14668771233333333333333358751/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(304808524177046401/1000000000000000000),(1331936647309439211/1000000000000000000),(48784287544359447/200000000000000000),(63321374576266589/20000000000000000),(5152234844897021/250000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(1139572888368071459/1000000000000000000),(1000000),(5)⟩
    b014_41_check rfl (b014_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_2 := job14.block.steps[2]'(by decide +kernel)
theorem s14_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_2 :=
  LocalHeight.absolute pe context job14 s14_2 b014_41 (14668771233333333333333358751/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(304808524177046401/1000000000000000000),(1331936647309439211/1000000000000000000),(52604848087671873/200000000000000000),(63321374576266589/20000000000000000),(2222293652081057/100000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(1183354891565712203/1000000000000000000),(1000000),(5)⟩
    b014_41_check rfl (b014_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_3 := job14.block.steps[3]'(by decide +kernel)
theorem s14_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_3 :=
  LocalHeight.absolute pe context job14 s14_3 b014_41 (14668771233333333333333358751/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(304808524177046401/1000000000000000000),(1331936647309439211/1000000000000000000),(5672461732296003/20000000000000000),(63321374576266589/20000000000000000),(4792666895775469/200000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(614409492225566747/500000000000000000),(1000000),(5)⟩
    b014_41_check rfl (b014_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_4 := job14.block.steps[4]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000708472321, Lean charge ≤ 0.000708472321. -/
def b014_42 : PairBlock :=
  ⟨.square (14622497633333333333333358671/48124544000000000000000083200) (303846985715507939/1000000000000000000) (83245885727656157/62500000000000000) (250073457718673987/250000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (144231/1000000), (80862936363704223/62500000000000000), (795687878765259/250000000000000000), 3, 31016429, (163327547967065981/1000000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14622497633333333333333358671/48124544000000000000000083200), 700, (708472320914319/1000000000000000000)⟩

theorem b014_42_check : b014_42.check r 232 = true := by decide +kernel

theorem b014_42_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((303846985715507939/1000000000000000000):ℚ):ℝ)*ℓ + (((83245885727656157/62500000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14622497633333333333333358671/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14622497633333333333333358671/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14622497633333333333333358671/48124544000000000000000083200) (598/5) (166491771455312314114609242867/125000000000000000000000000000) (2742848229228628463585711/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14622497633333333333333358671/48124544000000000000000083200) (598/5) (166491771455312314114609242867/125000000000000000000000000000) (2742848229228628463585711/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_4 :=
  LocalHeight.absolute pe context job14 s14_4 b014_42 (14622497633333333333333358671/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(303846985715507939/1000000000000000000),(83245885727656157/62500000000000000),(38459597875990939/200000000000000000),(3175736820759487651/1000000000000000000),(16346619018512401/1000000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(8094583016470087/8000000000000000),(1000000),(5)⟩
    b014_42_check rfl (b014_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_5 := job14.block.steps[5]'(by decide +kernel)
theorem s14_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_5 :=
  LocalHeight.absolute pe context job14 s14_5 b014_42 (14622497633333333333333358671/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(303846985715507939/1000000000000000000),(83245885727656157/62500000000000000),(207357881565841767/1000000000000000000),(3175736820759487651/1000000000000000000),(17626810874996937/1000000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(525348384112682327/500000000000000000),(1000000),(5)⟩
    b014_42_check rfl (b014_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_6 := job14.block.steps[6]'(by decide +kernel)
theorem s14_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_6 :=
  LocalHeight.absolute pe context job14 s14_6 b014_42 (14622497633333333333333358671/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(303846985715507939/1000000000000000000),(83245885727656157/62500000000000000),(111798597546739963/500000000000000000),(3175736820759487651/1000000000000000000),(148494230132849/7812500000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(136383022635382873/125000000000000000),(1000000),(5)⟩
    b014_42_check rfl (b014_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_7 := job14.block.steps[7]'(by decide +kernel)
theorem s14_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_7 :=
  LocalHeight.absolute pe context job14 s14_7 b014_42 (14622497633333333333333358671/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(303846985715507939/1000000000000000000),(83245885727656157/62500000000000000),(241108296806151191/1000000000000000000),(3175736820759487651/1000000000000000000),(10247911282902391/500000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1132982496227799043/1000000000000000000),(1000000),(5)⟩
    b014_42_check rfl (b014_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_8 := job14.block.steps[8]'(by decide +kernel)
theorem s14_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_8 :=
  LocalHeight.absolute pe context job14 s14_8 b014_42 (14622497633333333333333358671/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(303846985715507939/1000000000000000000),(83245885727656157/62500000000000000),(129995393646282497/500000000000000000),(3175736820759487651/1000000000000000000),(884038436782049/40000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1176511298798516907/1000000000000000000),(1000000),(5)⟩
    b014_42_check rfl (b014_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_9 := job14.block.steps[9]'(by decide +kernel)
theorem s14_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_9 :=
  LocalHeight.absolute pe context job14 s14_9 b014_42 (14622497633333333333333358671/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(303846985715507939/1000000000000000000),(83245885727656157/62500000000000000),(35044008425057273/125000000000000000),(3175736820759487651/1000000000000000000),(5957951577684717/250000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(610856231587477323/500000000000000000),(1000000),(5)⟩
    b014_42_check rfl (b014_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_10 := job14.block.steps[10]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000387819499, Lean charge ≤ 0.000387819499. -/
def b014_43 : PairBlock :=
  ⟨.square (14576224033333333333333358591/48124544000000000000000083200) (151442723626984739/500000000000000000) (1331931599232597933/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (144711/1000000), (64726544746206069/50000000000000000), (624485084597977/200000000000000000), 3, 32849122, (163327372166657017/1000000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14576224033333333333333358591/48124544000000000000000083200), 700, (387819499407887/1000000000000000000)⟩

theorem b014_43_check : b014_43.check r 232 = true := by decide +kernel

theorem b014_43_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((151442723626984739/500000000000000000):ℚ):ℝ)*ℓ + (((1331931599232597933/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14576224033333333333333358591/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14576224033333333333333358591/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14576224033333333333333358591/48124544000000000000000083200) (598/5) (2663863198465195867141528833/2000000000000000000000000000) (45600511601377619490389/8000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14576224033333333333333358591/48124544000000000000000083200) (598/5) (2663863198465195867141528833/2000000000000000000000000000) (45600511601377619490389/8000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_10 :=
  LocalHeight.absolute pe context job14 s14_10 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(190080220630419001/1000000000000000000),(3185464147799489469/1000000000000000000),(16257200000612183/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(125746411297141947/125000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_11 := job14.block.steps[11]'(by decide +kernel)
theorem s14_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_11 :=
  LocalHeight.absolute pe context job14 s14_11 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(204966427390010509/1000000000000000000),(3185464147799489469/1000000000000000000),(3506077794353211/200000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(522310182785763113/500000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_12 := job14.block.steps[12]'(by decide +kernel)
theorem s14_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_12 :=
  LocalHeight.absolute pe context job14 s14_12 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(221018453249318723/1000000000000000000),(3185464147799489469/1000000000000000000),(2362911029342727/125000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(108475432510374093/100000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_13 := job14.block.steps[13]'(by decide +kernel)
theorem s14_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_13 :=
  LocalHeight.absolute pe context job14 s14_13 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(119163799893362579/500000000000000000),(3185464147799489469/1000000000000000000),(4076741328001801/200000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(563215108862772391/500000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_14 := job14.block.steps[14]'(by decide +kernel)
theorem s14_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_14 :=
  LocalHeight.absolute pe context job14 s14_14 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(51398463779880353/200000000000000000),(3185464147799489469/1000000000000000000),(137375403695083/6250000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(233941456796472639/200000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_15 := job14.block.steps[15]'(by decide +kernel)
theorem s14_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_15 :=
  LocalHeight.absolute pe context job14 s14_15 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(13855938639166063/50000000000000000),(3185464147799489469/1000000000000000000),(11850720969601199/500000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(303661760105312417/250000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_16 := job14.block.steps[16]'(by decide +kernel)
theorem s14_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_16 :=
  LocalHeight.absolute pe context job14 s14_16 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(37352679721040099/125000000000000000),(3185464147799489469/1000000000000000000),(12778814813445773/500000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(78832085439630941/62500000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_17 := job14.block.steps[17]'(by decide +kernel)
theorem s14_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_17 :=
  LocalHeight.absolute pe context job14 s14_17 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(322223755442744593/1000000000000000000),(3185464147799489469/1000000000000000000),(3444898172339561/125000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1309772598060375231/1000000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_18 := job14.block.steps[18]'(by decide +kernel)
theorem s14_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_18 :=
  LocalHeight.absolute pe context job14 s14_18 b014_43 (14576224033333333333333358591/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(151442723626984739/500000000000000000),(1331931599232597933/1000000000000000000),(173729417385583739/500000000000000000),(3185464147799489469/1000000000000000000),(29717493751428001/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1360093616278509487/1000000000000000000),(1000000),(5)⟩
    b014_43_check rfl (b014_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_19 := job14.block.steps[19]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 6.26527285e-05, Lean charge ≤ 6.26527285e-05. -/
def b014_44 : PairBlock :=
  ⟨.square (14483676833333333333333358431/48124544000000000000000083200) (60192474066178511/200000000000000000) (332981537228570023/250000000000000000) (250073457718673987/250000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (145673/1000000), (40498146660964359/31250000000000000), (375617779678547/125000000000000000), 3, 36854592, (32665409761730793/200000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14483676833333333333333358431/48124544000000000000000083200), 700, (2506109139407/40000000000000000)⟩

theorem b014_44_check : b014_44.check r 232 = true := by decide +kernel

theorem b014_44_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((60192474066178511/200000000000000000):ℚ):ℝ)*ℓ + (((332981537228570023/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14483676833333333333333358431/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14483676833333333333333358431/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14483676833333333333333358431/48124544000000000000000083200) (598/5) (332981537228570023044422782413/250000000000000000000000000000) (6154257143325651859072529/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14483676833333333333333358431/48124544000000000000000083200) (598/5) (332981537228570023044422782413/250000000000000000000000000000) (6154257143325651859072529/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_19 :=
  LocalHeight.absolute pe context job14 s14_19 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(74061736049861113/500000000000000000),(641019739887511359/200000000000000000),(641266342793129/50000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(222008229441173677/250000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_20 := job14.block.steps[20]'(by decide +kernel)
theorem s14_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_20 :=
  LocalHeight.absolute pe context job14 s14_20 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(2495684682843301/15625000000000000),(641019739887511359/200000000000000000),(6914873670276617/500000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(461075420376623563/500000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_21 := job14.block.steps[21]'(by decide +kernel)
theorem s14_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_21 :=
  LocalHeight.absolute pe context job14 s14_21 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(8611632652997899/50000000000000000),(641019739887511359/200000000000000000),(14912829408017123/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(478789781375674229/500000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_22 := job14.block.steps[22]'(by decide +kernel)
theorem s14_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_22 :=
  LocalHeight.absolute pe context job14 s14_22 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(185721120590667589/1000000000000000000),(641019739887511359/200000000000000000),(16080733470849071/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(994369444211597501/1000000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_23 := job14.block.steps[23]'(by decide +kernel)
theorem s14_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_23 :=
  LocalHeight.absolute pe context job14 s14_23 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(200265942727165397/1000000000000000000),(641019739887511359/200000000000000000),(17340102396763681/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(32267899388064743/31250000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_24 := job14.block.steps[24]'(by decide +kernel)
theorem s14_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_24 :=
  LocalHeight.absolute pe context job14 s14_24 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(215949848293213581/1000000000000000000),(641019739887511359/200000000000000000),(1869809929225657/100000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(1072243875821895577/1000000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_25 := job14.block.steps[25]'(by decide +kernel)
theorem s14_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_25 :=
  LocalHeight.absolute pe context job14 s14_25 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(232862045052736621/1000000000000000000),(641019739887511359/200000000000000000),(20162448245307811/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(222687824246551057/200000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_26 := job14.block.steps[26]'(by decide +kernel)
theorem s14_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_26 :=
  LocalHeight.absolute pe context job14 s14_26 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(62774681777637999/250000000000000000),(641019739887511359/200000000000000000),(2174147825886611/100000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(289054268494021619/250000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_27 := job14.block.steps[27]'(by decide +kernel)
theorem s14_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_27 :=
  LocalHeight.absolute pe context job14 s14_27 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(135381811025193697/500000000000000000),(641019739887511359/200000000000000000),(23444170625000971/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(120063854112987293/100000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_28 := job14.block.steps[28]'(by decide +kernel)
theorem s14_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_28 :=
  LocalHeight.absolute pe context job14 s14_28 b014_44 (14483676833333333333333358431/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(60192474066178511/200000000000000000),(332981537228570023/250000000000000000),(291968580922225549/1000000000000000000),(641019739887511359/200000000000000000),(25280210009180093/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(311691666489843791/250000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_29 := job14.block.steps[29]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 7.08714013e-06, Lean charge ≤ 7.08714013e-06. -/
def b014_45 : PairBlock :=
  ⟨.square (14437403233333333333333358351/48124544000000000000000083200) (300000831869354093/1000000000000000000) (266384652599188417/200000000000000000) (250073457718673987/250000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (73077/500000), (162078196754038029/125000000000000000), (1473934415320657/500000000000000000), 3, 39036919, (163326900557533379/1000000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14437403233333333333333358351/48124544000000000000000083200), 700, (221473129053/31250000000000000)⟩

theorem b014_45_check : b014_45.check r 232 = true := by decide +kernel

theorem b014_45_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((300000831869354093/1000000000000000000):ℚ):ℝ)*ℓ + (((266384652599188417/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14437403233333333333333358351/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14437403233333333333333358351/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14437403233333333333333358351/48124544000000000000000083200) (598/5) (66596163149797104256943753481/50000000000000000000000000000) (1278950067631914352082173/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14437403233333333333333358351/48124544000000000000000083200) (598/5) (66596163149797104256943753481/50000000000000000000000000000) (1278950067631914352082173/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_29 :=
  LocalHeight.absolute pe context job14 s14_29 b014_45 (14437403233333333333333358351/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(300000831869354093/1000000000000000000),(266384652599188417/200000000000000000),(1583650237886743/8000000000000000),(643001407432313391/200000000000000000),(17246225335041267/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1026601192636555053/1000000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_30 := job14.block.steps[30]'(by decide +kernel)
theorem s14_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_30 :=
  LocalHeight.absolute pe context job14 s14_30 b014_45 (14437403233333333333333358351/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(300000831869354093/1000000000000000000),(266384652599188417/200000000000000000),(106729651571069433/500000000000000000),(643001407432313391/200000000000000000),(1859687021175941/100000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1066042861666678647/1000000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_31 := job14.block.steps[31]'(by decide +kernel)
theorem s14_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_31 :=
  LocalHeight.absolute pe context job14 s14_31 b014_45 (14437403233333333333333358351/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(300000831869354093/1000000000000000000),(266384652599188417/200000000000000000),(230176451884882283/1000000000000000000),(643001407432313391/200000000000000000),(4010658273962497/200000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(221399973244101783/200000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_32 := job14.block.steps[32]'(by decide +kernel)
theorem s14_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_32 :=
  LocalHeight.absolute pe context job14 s14_32 b014_45 (14437403233333333333333358351/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(300000831869354093/1000000000000000000),(266384652599188417/200000000000000000),(248202810664261669/1000000000000000000),(643001407432313391/200000000000000000),(21623772720009257/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(574765212487013337/500000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_33 := job14.block.steps[33]'(by decide +kernel)
theorem s14_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_33 :=
  LocalHeight.absolute pe context job14 s14_33 b014_45 (14437403233333333333333358351/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(300000831869354093/1000000000000000000),(266384652599188417/200000000000000000),(133820455387959357/500000000000000000),(643001407432313391/200000000000000000),(23317246930870723/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1193694993344963947/1000000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_34 := job14.block.steps[34]'(by decide +kernel)
theorem s14_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_34 :=
  LocalHeight.absolute pe context job14 s14_34 b014_45 (14437403233333333333333358351/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(300000831869354093/1000000000000000000),(266384652599188417/200000000000000000),(288601313293981209/1000000000000000000),(643001407432313391/200000000000000000),(12571673118171939/500000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1239556349427662101/1000000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_35 := job14.block.steps[35]'(by decide +kernel)
theorem s14_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_35 :=
  LocalHeight.absolute pe context job14 s14_35 b014_45 (14437403233333333333333358351/48124544000000000000000083200) (250073457718673987/250000000000000000) ⟨(300000831869354093/1000000000000000000),(266384652599188417/200000000000000000),(300439009512329507/1000000000000000000),(643001407432313391/200000000000000000),(26174662730581041/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(158090326556457353/125000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 15 (absolute), plan cells all; engine pair fee 0.000264514291, Lean charge ≤ 0.000264514291. -/
def b015_46 : PairBlock :=
  ⟨.square (28817504633333333333333383277/96249088000000000000000166400) (5988109650105637/20000000000000000) (1331921419888069673/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (17631/125000), (322159881066783537/250000000000000000), (3613372977738821/1000000000000000000), 3, 21196376, (163329007812420383/1000000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28817504633333333333333383277/96249088000000000000000166400), 700, (132257145722629/500000000000000000)⟩

theorem b015_46_check : b015_46.check r 232 = true := by decide +kernel

theorem b015_46_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((5988109650105637/20000000000000000):ℚ):ℝ)*ℓ + (((1331921419888069673/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28817504633333333333333383277/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28817504633333333333333383277/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28817504633333333333333383277/96249088000000000000000166400) (598/5) (33298035497201741828105279979/25000000000000000000000000000) (654834266086057298240007/100000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28817504633333333333333383277/96249088000000000000000166400) (598/5) (33298035497201741828105279979/25000000000000000000000000000) (654834266086057298240007/100000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_0 :=
  LocalHeight.absolute pe context job15 s15_0 b015_46 (28817504633333333333333383277/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(5988109650105637/20000000000000000),(1331921419888069673/1000000000000000000),(14593346206184339/62500000000000000),(80529317216976213/25000000000000000),(20420355012341661/1000000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(557473928231474221/500000000000000000),(1000000),(5)⟩
    b015_46_check rfl (b015_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_1 := job15.block.steps[1]'(by decide +kernel)
theorem s15_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_1 :=
  LocalHeight.absolute pe context job15 s15_1 b015_46 (28817504633333333333333383277/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(5988109650105637/20000000000000000),(1331921419888069673/1000000000000000000),(251779677075436833/1000000000000000000),(80529317216976213/25000000000000000),(5504895773786721/250000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(1157783774301226131/1000000000000000000),(1000000),(5)⟩
    b015_46_check rfl (b015_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_2 := job15.block.steps[2]'(by decide +kernel)
theorem s15_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_2 :=
  LocalHeight.absolute pe context job15 s15_2 b015_46 (28817504633333333333333383277/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(5988109650105637/20000000000000000),(1331921419888069673/1000000000000000000),(271497900877878729/1000000000000000000),(80529317216976213/25000000000000000),(2968006918776861/125000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(240453086709842621/200000000000000000),(1000000),(5)⟩
    b015_46_check rfl (b015_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_3 := job15.block.steps[3]'(by decide +kernel)
theorem s15_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_3 :=
  LocalHeight.absolute pe context job15 s15_3 b015_46 (28817504633333333333333383277/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(5988109650105637/20000000000000000),(1331921419888069673/1000000000000000000),(146380182541519323/500000000000000000),(80529317216976213/25000000000000000),(5120716064768051/200000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(124845606303272459/100000000000000000),(1000000),(5)⟩
    b015_46_check rfl (b015_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_4 := job15.block.steps[4]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0.00010661602, Lean charge ≤ 0.00010661602. -/
def b015_47 : PairBlock :=
  ⟨.square (28724957433333333333333383117/96249088000000000000000166400) (298443944043743389/1000000000000000000) (26638366983420951/20000000000000000) (250073457718673987/250000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (141529/1000000), (20147860586851479/15625000000000000), (221546471049507/62500000000000000), 3, 22451509, (163328750044095759/1000000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28724957433333333333333383117/96249088000000000000000166400), 700, (106616020114461/1000000000000000000)⟩

theorem b015_47_check : b015_47.check r 232 = true := by decide +kernel

theorem b015_47_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((298443944043743389/1000000000000000000):ℚ):ℝ)*ℓ + (((26638366983420951/20000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28724957433333333333333383117/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28724957433333333333333383117/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28724957433333333333333383117/96249088000000000000000166400) (598/5) (166489793646380943781993107909/125000000000000000000000000000) (3402117873018739335630697/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28724957433333333333333383117/96249088000000000000000166400) (598/5) (166489793646380943781993107909/125000000000000000000000000000) (3402117873018739335630697/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_4 :=
  LocalHeight.absolute pe context job15 s15_4 b015_47 (28724957433333333333333383117/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(298443944043743389/1000000000000000000),(26638366983420951/20000000000000000),(7939724547468781/40000000000000000),(1615590414995416179/500000000000000000),(8733685435145297/500000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(102799226050650221/100000000000000000),(1000000),(5)⟩
    b015_47_check rfl (b015_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_5 := job15.block.steps[5]'(by decide +kernel)
theorem s15_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_5 :=
  LocalHeight.absolute pe context job15 s15_5 b015_47 (28724957433333333333333383117/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(298443944043743389/1000000000000000000),(26638366983420951/20000000000000000),(42807635890733253/200000000000000000),(1615590414995416179/500000000000000000),(4708833711505659/250000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(213497474778313901/200000000000000000),(1000000),(5)⟩
    b015_47_check rfl (b015_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_6 := job15.block.steps[6]'(by decide +kernel)
theorem s15_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_6 :=
  LocalHeight.absolute pe context job15 s15_6 b015_47 (28724957433333333333333383117/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(298443944043743389/1000000000000000000),(26638366983420951/20000000000000000),(230800663120964413/1000000000000000000),(1615590414995416179/500000000000000000),(10155215727548483/500000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(1108499876114302523/1000000000000000000),(1000000),(5)⟩
    b015_47_check rfl (b015_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_7 := job15.block.steps[7]'(by decide +kernel)
theorem s15_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_7 :=
  LocalHeight.absolute pe context job15 s15_7 b015_47 (28724957433333333333333383117/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(298443944043743389/1000000000000000000),(26638366983420951/20000000000000000),(124437953623615671/500000000000000000),(1615590414995416179/500000000000000000),(438021016631197/20000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(115108806473830677/100000000000000000),(1000000),(5)⟩
    b015_47_check rfl (b015_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_8 := job15.block.steps[8]'(by decide +kernel)
theorem s15_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_8 :=
  LocalHeight.absolute pe context job15 s15_8 b015_47 (28724957433333333333333383117/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(298443944043743389/1000000000000000000),(26638366983420951/20000000000000000),(268366721180821197/1000000000000000000),(1615590414995416179/500000000000000000),(11808120093042071/500000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(298828119274943673/250000000000000000),(1000000),(5)⟩
    b015_47_check rfl (b015_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_9 := job15.block.steps[9]'(by decide +kernel)
theorem s15_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_9 :=
  LocalHeight.absolute pe context job15 s15_9 b015_47 (28724957433333333333333383117/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(298443944043743389/1000000000000000000),(26638366983420951/20000000000000000),(289383965824381057/1000000000000000000),(1615590414995416179/500000000000000000),(12732877632591039/500000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(99298878108703/80000000000000),(1000000),(5)⟩
    b015_47_check rfl (b015_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_10 := job15.block.steps[10]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 2.33631565e-05, Lean charge ≤ 2.33631565e-05. -/
def b015_48 : PairBlock :=
  ⟨.square (28632410233333333333333382957/96249088000000000000000166400) (297482405582204927/1000000000000000000) (1331915158457975557/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (14201/100000), (322567747238626461/250000000000000000), (3477417587124513/1000000000000000000), 3, 23780964, (81664253343115999/500000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28632410233333333333333382957/96249088000000000000000166400), 700, (23363156468297/1000000000000000000)⟩

theorem b015_48_check : b015_48.check r 232 = true := by decide +kernel

theorem b015_48_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((297482405582204927/1000000000000000000):ℚ):ℝ)*ℓ + (((1331915158457975557/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28632410233333333333333382957/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28632410233333333333333382957/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28632410233333333333333382957/96249088000000000000000166400) (598/5) (41622348701811736178921152359/31250000000000000000000000000) (883766062754607026282547/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28632410233333333333333382957/96249088000000000000000166400) (598/5) (41622348701811736178921152359/31250000000000000000000000000) (883766062754607026282547/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_10 :=
  LocalHeight.absolute pe context job15 s15_10 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(196164653955600873/1000000000000000000),(648250273181336511/200000000000000000),(2171275470434591/125000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(255511790711216087/250000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_11 := job15.block.steps[11]'(by decide +kernel)
theorem s15_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_11 :=
  LocalHeight.absolute pe context job15 s15_11 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(5288184137219319/25000000000000000),(648250273181336511/200000000000000000),(18730558059266979/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(26532846689940927/25000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_12 := job15.block.steps[12]'(by decide +kernel)
theorem s15_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_12 :=
  LocalHeight.absolute pe context job15 s15_12 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(114046606889608137/500000000000000000),(648250273181336511/200000000000000000),(20197449033341111/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(68880574112876583/62500000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_13 := job15.block.steps[13]'(by decide +kernel)
theorem s15_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_13 :=
  LocalHeight.absolute pe context job15 s15_13 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(122978211476123803/500000000000000000),(648250273181336511/200000000000000000),(21779220147292099/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(114443107788643769/100000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_14 := job15.block.steps[14]'(by decide +kernel)
theorem s15_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_14 :=
  LocalHeight.absolute pe context job15 s15_14 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(26521859633237867/100000000000000000),(648250273181336511/200000000000000000),(23484868284168089/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1188399731074788949/1000000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_15 := job15.block.steps[15]'(by decide +kernel)
theorem s15_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_15 :=
  LocalHeight.absolute pe context job15 s15_15 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(17874330896761613/62500000000000000),(648250273181336511/200000000000000000),(1582755932589313/62500000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1234057644980148933/1000000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_16 := job15.block.steps[16]'(by decide +kernel)
theorem s15_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_16 :=
  LocalHeight.absolute pe context job15 s15_16 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(154193328848012067/500000000000000000),(648250273181336511/200000000000000000),(13653680655766637/500000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1281469720425333493/1000000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_17 := job15.block.steps[17]'(by decide +kernel)
theorem s15_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_17 :=
  LocalHeight.absolute pe context job15 s15_17 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(41567259913381461/125000000000000000),(648250273181336511/200000000000000000),(14722973992006853/500000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(166337918962590101/125000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_18 := job15.block.steps[18]'(by decide +kernel)
theorem s15_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_18 :=
  LocalHeight.absolute pe context job15 s15_18 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(89645232234903423/250000000000000000),(648250273181336511/200000000000000000),(31752018907481777/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(138182852236242799/100000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_19 := job15.block.steps[19]'(by decide +kernel)
theorem s15_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_19 :=
  LocalHeight.absolute pe context job15 s15_19 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(96665833629590621/250000000000000000),(648250273181336511/200000000000000000),(6847738135300857/200000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1434917904711020967/1000000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_20 := job15.block.steps[20]'(by decide +kernel)
theorem s15_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_20 :=
  LocalHeight.absolute pe context job15 s15_20 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(208472512332128041/500000000000000000),(648250273181336511/200000000000000000),(2307506694804833/62500000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(298009392618432567/200000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_21 := job15.block.steps[21]'(by decide +kernel)
theorem s15_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_21 :=
  LocalHeight.absolute pe context job15 s15_21 b015_48 (28632410233333333333333382957/96249088000000000000000166400) (250073457718673987/250000000000000000) ⟨(297482405582204927/1000000000000000000),(1331915158457975557/1000000000000000000),(449598237207622727/1000000000000000000),(648250273181336511/200000000000000000),(9952879933410363/250000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(7736470305830189/5000000000000000),(1000000),(4)⟩
    b015_48_check rfl (b015_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_22 := job15.block.steps[22]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b015_49 : PairBlock :=
  ⟨.square (2181136048717948717948721729/7403776000000000000000012800) (294597790197589543/1000000000000000000) (665952409263800067/500000000000000000) (250073457718673987/250000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (35863/250000), (323150560982898789/250000000000000000), (3283146339033737/1000000000000000000), 3, 28257209, (163327855655521077/1000000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (2181136048717948717948721729/7403776000000000000000012800), 700, (0)⟩

theorem b015_49_check : b015_49.check r 232 = true := by decide +kernel

theorem b015_49_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((294597790197589543/1000000000000000000):ℚ):ℝ)*ℓ + (((665952409263800067/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2181136048717948717948721729/7403776000000000000000012800):ℚ)*ℓ)) (Real.exp (((2181136048717948717948721729/7403776000000000000000012800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (2181136048717948717948721729/7403776000000000000000012800) (598/5) (166488102315950016859933395999/125000000000000000000000000000) (3965894683327713355534667/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (2181136048717948717948721729/7403776000000000000000012800) (598/5) (166488102315950016859933395999/125000000000000000000000000000) (3965894683327713355534667/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_22 :=
  LocalHeight.absolute pe context job15 s15_22 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(60256303976352453/500000000000000000),(817960808870321959/250000000000000000),(10873607236783017/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(801081682317329747/1000000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_23 := job15.block.steps[23]'(by decide +kernel)
theorem s15_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_23 :=
  LocalHeight.absolute pe context job15 s15_23 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(129950599939307551/1000000000000000000),(817960808870321959/250000000000000000),(586258901839919/50000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(831858968381949177/1000000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_24 := job15.block.steps[24]'(by decide +kernel)
theorem s15_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_24 :=
  LocalHeight.absolute pe context job15 s15_24 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(70063865978293797/500000000000000000),(817960808870321959/250000000000000000),(12643439936799927/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(863818707320491879/1000000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_25 := job15.block.steps[25]'(by decide +kernel)
theorem s15_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_25 :=
  LocalHeight.absolute pe context job15 s15_25 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(151101890044894013/1000000000000000000),(817960808870321959/250000000000000000),(13633615876345107/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(897006328570631917/1000000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_26 := job15.block.steps[26]'(by decide +kernel)
theorem s15_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_26 :=
  LocalHeight.absolute pe context job15 s15_26 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(162935493612446837/1000000000000000000),(817960808870321959/250000000000000000),(14701337831543867/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(931469006953603997/1000000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_27 := job15.block.steps[27]'(by decide +kernel)
theorem s15_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_27 :=
  LocalHeight.absolute pe context job15 s15_27 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(175695850467813553/1000000000000000000),(817960808870321959/250000000000000000),(3963169712229027/250000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(241813932432811717/250000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_28 := job15.block.steps[28]'(by decide +kernel)
theorem s15_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_28 :=
  LocalHeight.absolute pe context job15 s15_28 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(94727769828446323/500000000000000000),(817960808870321959/250000000000000000),(2136773448499151/125000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(251104341559838887/250000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_29 := job15.block.steps[29]'(by decide +kernel)
theorem s15_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_29 :=
  LocalHeight.absolute pe context job15 s15_29 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(204292824281925099/1000000000000000000),(817960808870321959/250000000000000000),(9216462784568437/500000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(521503370098161643/500000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_30 := job15.block.steps[30]'(by decide +kernel)
theorem s15_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_30 :=
  LocalHeight.absolute pe context job15 s15_30 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(220292096650588121/1000000000000000000),(817960808870321959/250000000000000000),(9938253669217747/500000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(270769676197464243/250000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_31 := job15.block.steps[31]'(by decide +kernel)
theorem s15_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_31 :=
  LocalHeight.absolute pe context job15 s15_31 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(47508871657422819/200000000000000000),(817960808870321959/250000000000000000),(21433143778130037/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(224938044129699731/200000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_32 := job15.block.steps[32]'(by decide +kernel)
theorem s15_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_32 :=
  LocalHeight.absolute pe context job15 s15_32 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(32018467191958487/125000000000000000),(817960808870321959/250000000000000000),(23111688808912879/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1167900436808786417/1000000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_33 := job15.block.steps[33]'(by decide +kernel)
theorem s15_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_33 :=
  LocalHeight.absolute pe context job15 s15_33 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(138104023850017487/500000000000000000),(817960808870321959/250000000000000000),(24921689749735419/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1212770774793146061/1000000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_34 := job15.block.steps[34]'(by decide +kernel)
theorem s15_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_34 :=
  LocalHeight.absolute pe context job15 s15_34 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(297839388894237221/1000000000000000000),(817960808870321959/250000000000000000),(5374688324312741/200000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(314841253979506709/250000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_35 := job15.block.steps[35]'(by decide +kernel)
theorem s15_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_35 :=
  LocalHeight.absolute pe context job15 s15_35 b015_49 (2181136048717948717948721729/7403776000000000000000012800) (250073457718673987/250000000000000000) ⟨(294597790197589543/1000000000000000000),(665952409263800067/500000000000000000),(75094729676809683/250000000000000000),(817960808870321959/250000000000000000),(27102578225789517/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(158090326556457353/125000000000000000),(1000000),(4)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 16 (absolute), plan cells all; engine pair fee 3.42322877e-06, Lean charge ≤ 3.42322877e-06. -/
def b016_50 : PairBlock :=
  ⟨.square (786040744444444444444445807/2673585777777777777777782400) (2940024408335173/10000000000000000) (1331902532411231093/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(76007037767/200000000000), (19542063609/50000000000), (1000000000000000001/1000000000000000000), (21/50), (138347/1000000), (320927455385373843/250000000000000000), (4024181538208719/1000000000000000000), 3, 15345014, (81665383021620277/500000000000000000), 20, [((76007037767/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (786040744444444444444445807/2673585777777777777777782400), 700, (684645754433/200000000000000000)⟩

theorem b016_50_check : b016_50.check r 232 = true := by decide +kernel

theorem b016_50_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((2940024408335173/10000000000000000):ℚ):ℝ)*ℓ + (((1331902532411231093/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((786040744444444444444445807/2673585777777777777777782400):ℚ)*ℓ)) (Real.exp (((786040744444444444444445807/2673585777777777777777782400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (786040744444444444444445807/2673585777777777777777782400) (598/5) (166487816551403886745500373143/125000000000000000000000000000) (4061149532037751499875619/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (786040744444444444444445807/2673585777777777777777782400) (598/5) (166487816551403886745500373143/125000000000000000000000000000) (4061149532037751499875619/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_0 :=
  LocalHeight.absolute pe context job16 s16_0 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(120483812533298671/500000000000000000),(3278229067663974329/1000000000000000000),(10913472195608641/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(226553044668046827/200000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_1 := job16.block.steps[1]'(by decide +kernel)
theorem s16_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_1 :=
  LocalHeight.absolute pe context job16 s16_1 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(64959774697688817/250000000000000000),(3278229067663974329/1000000000000000000),(23536330070906297/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(11762856783604309/10000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_2 := job16.block.steps[2]'(by decide +kernel)
theorem s16_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_2 :=
  LocalHeight.absolute pe context job16 s16_2 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(140094249677175651/500000000000000000),(3278229067663974329/1000000000000000000),(6344896739526557/250000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(610739087238146313/500000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_3 := job16.block.steps[3]'(by decide +kernel)
theorem s16_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_3 :=
  LocalHeight.absolute pe context job16 s16_3 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(37766446396921369/125000000000000000),(3278229067663974329/1000000000000000000),(855224975898389/31250000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(634203475469316779/500000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_4 := job16.block.steps[4]'(by decide +kernel)
theorem s16_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_4 :=
  LocalHeight.absolute pe context job16 s16_4 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(65158624648225141/200000000000000000),(3278229067663974329/1000000000000000000),(29510472131099481/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1317138715048458737/1000000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_5 := job16.block.steps[5]'(by decide +kernel)
theorem s16_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_5 :=
  LocalHeight.absolute pe context job16 s16_5 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(351307739003542111/1000000000000000000),(3278229067663974329/1000000000000000000),(6364319257672357/200000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1367742736978613827/1000000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_6 := job16.block.steps[6]'(by decide +kernel)
theorem s16_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_6 :=
  LocalHeight.absolute pe context job16 s16_6 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(37882054187017781/100000000000000000),(3278229067663974329/1000000000000000000),(17156858518578931/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1420290948238450397/1000000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_7 := job16.block.steps[7]'(by decide +kernel)
theorem s16_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_7 :=
  LocalHeight.absolute pe context job16 s16_7 b016_50 (786040744444444444444445807/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(2940024408335173/10000000000000000),(1331902532411231093/1000000000000000000),(408488020644965721/1000000000000000000),(3278229067663974329/1000000000000000000),(37001009196284833/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1474858043921470411/1000000000000000000),(1000000),(4)⟩
    b016_50_check rfl (b016_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_8 := job16.block.steps[8]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_51 : PairBlock :=
  ⟨.square (1519/5200) (58423076923076923/200000000000000000) (53275796679886513/40000000000000000) (250073457718673987/250000000000000000),
   ⟨(153/400), (77/200), (1000000000000000001/1000000000000000000), (21/50), (142211/1000000), (161325504462327099/125000000000000000), (1724831845890967/500000000000000000), 3, 24359576, (81664204533561163/500000000000000000), 20, [((153/800), (-346573590279972143/500000000000000000))]⟩,
   (1519/5200), 700, (0)⟩

theorem b016_51_check : b016_51.check r 232 = true := by decide +kernel

theorem b016_51_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((58423076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((53275796679886513/40000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1519/5200):ℚ)*ℓ)) (Real.exp (((1519/5200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1519/5200) (598/5) (166486864624645353190846234173/125000000000000000000000000000) (4378458451548936384588609/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1519/5200) (598/5) (166486864624645353190846234173/125000000000000000000000000000) (4378458451548936384588609/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_8 :=
  LocalHeight.absolute pe context job16 s16_8 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(88596961236062469/500000000000000000),(3298635779337457321/1000000000000000000),(16250678716883847/1000000000000000000)⟩ ⟨(1519/5200),0,(971370633575043271/1000000000000000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_9 := job16.block.steps[9]'(by decide +kernel)
theorem s16_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_9 :=
  LocalHeight.absolute pe context job16 s16_9 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(38214186751129813/200000000000000000),(3298635779337457321/1000000000000000000),(175233569711541/10000000000000000)⟩ ⟨(1519/5200),0,(252172590822694783/250000000000000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_10 := job16.block.steps[10]'(by decide +kernel)
theorem s16_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_10 :=
  LocalHeight.absolute pe context job16 s16_10 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(20603472860080099/100000000000000000),(3298635779337457321/1000000000000000000),(118098159501587/6250000000000000)⟩ ⟨(1519/5200),0,(523721952171349211/500000000000000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_11 := job16.block.steps[11]'(by decide +kernel)
theorem s16_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_11 :=
  LocalHeight.absolute pe context job16 s16_11 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(222170418886910717/1000000000000000000),(3298635779337457321/1000000000000000000),(20375530082272761/1000000000000000000)⟩ ⟨(1519/5200),0,(217537268655039083/200000000000000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_12 := job16.block.steps[12]'(by decide +kernel)
theorem s16_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_12 :=
  LocalHeight.absolute pe context job16 s16_12 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(59892445515849653/250000000000000000),(3298635779337457321/1000000000000000000),(5492811920790657/250000000000000000)⟩ ⟨(1519/5200),0,(141184360379873023/125000000000000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_13 := job16.block.steps[13]'(by decide +kernel)
theorem s16_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_13 :=
  LocalHeight.absolute pe context job16 s16_13 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(129165891583250927/500000000000000000),(3298635779337457321/1000000000000000000),(947677381262089/40000000000000000)⟩ ⟨(1519/5200),0,(293217231075677589/250000000000000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_14 := job16.block.steps[14]'(by decide +kernel)
theorem s16_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_14 :=
  LocalHeight.absolute pe context job16 s16_14 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(55712627543588961/200000000000000000),(3298635779337457321/1000000000000000000),(204379021143167/8000000000000000)⟩ ⟨(1519/5200),0,(237876982400103/195312500000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_15 := job16.block.steps[15]'(by decide +kernel)
theorem s16_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_15 :=
  LocalHeight.absolute pe context job16 s16_15 b016_51 (1519/5200) (250073457718673987/250000000000000000) ⟨(58423076923076923/200000000000000000),(53275796679886513/40000000000000000),(75094729676809683/250000000000000000),(3298635779337457321/1000000000000000000),(6887032626646963/250000000000000000)⟩ ⟨(1519/5200),0,(158090326556457353/125000000000000000),(1000000),(4)⟩
    b016_51_check rfl (b016_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_16 := job16.block.steps[16]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_52 : PairBlock :=
  ⟨.square (121/416) (58173076923076923/200000000000000000) (266377909537329983/200000000000000000) (250073457718673987/250000000000000000),
   ⟨(77/200), (31/80), (1000000000000000001/1000000000000000000), (21/50), (70793/500000), (32238990717951891/25000000000000000), (353669760682703/100000000000000000), 3, 22605088, (2041609005861849/12500000000000000), 20, [((77/400), (-346573590279972143/500000000000000000))]⟩,
   (121/416), 700, (0)⟩

theorem b016_52_check : b016_52.check r 232 = true := by decide +kernel

theorem b016_52_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((58173076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((266377909537329983/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((121/416):ℚ)*ℓ)) (Real.exp (((121/416):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (121/416) (598/5) (166486193460831239445717951021/125000000000000000000000000000) (4602179722920184760682993/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (121/416) (598/5) (166486193460831239445717951021/125000000000000000000000000000) (4602179722920184760682993/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_16 :=
  LocalHeight.absolute pe context job16 s16_16 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(88596961236062469/500000000000000000),(331229382929317283/100000000000000000),(4096371687732421/250000000000000000)⟩ ⟨(121/416),0,(971370633575043271/1000000000000000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_17 := job16.block.steps[17]'(by decide +kernel)
theorem s16_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_17 :=
  LocalHeight.absolute pe context job16 s16_17 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(38214186751129813/200000000000000000),(331229382929317283/100000000000000000),(17668722549067493/1000000000000000000)⟩ ⟨(121/416),0,(252172590822694783/250000000000000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_18 := job16.block.steps[18]'(by decide +kernel)
theorem s16_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_18 :=
  LocalHeight.absolute pe context job16 s16_18 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(20603472860080099/100000000000000000),(331229382929317283/100000000000000000),(1905245546020861/100000000000000000)⟩ ⟨(121/416),0,(523721952171349211/500000000000000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_19 := job16.block.steps[19]'(by decide +kernel)
theorem s16_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_19 :=
  LocalHeight.absolute pe context job16 s16_19 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(222170418886910717/1000000000000000000),(331229382929317283/100000000000000000),(164356447640247/8000000000000000)⟩ ⟨(121/416),0,(217537268655039083/200000000000000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_20 := job16.block.steps[20]'(by decide +kernel)
theorem s16_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_20 :=
  LocalHeight.absolute pe context job16 s16_20 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(59892445515849653/250000000000000000),(331229382929317283/100000000000000000),(692297215099967/31250000000000000)⟩ ⟨(121/416),0,(141184360379873023/125000000000000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_21 := job16.block.steps[21]'(by decide +kernel)
theorem s16_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_21 :=
  LocalHeight.absolute pe context job16 s16_21 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(129165891583250927/500000000000000000),(331229382929317283/100000000000000000),(23888471745325513/1000000000000000000)⟩ ⟨(121/416),0,(293217231075677589/250000000000000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_22 := job16.block.steps[22]'(by decide +kernel)
theorem s16_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_22 :=
  LocalHeight.absolute pe context job16 s16_22 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(55712627543588961/200000000000000000),(331229382929317283/100000000000000000),(515186134907401/20000000000000000)⟩ ⟨(121/416),0,(237876982400103/195312500000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_23 := job16.block.steps[23]'(by decide +kernel)
theorem s16_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_23 :=
  LocalHeight.absolute pe context job16 s16_23 b016_52 (121/416) (250073457718673987/250000000000000000) ⟨(58173076923076923/200000000000000000),(266377909537329983/200000000000000000),(75094729676809683/250000000000000000),(331229382929317283/100000000000000000),(1111066276781659/40000000000000000)⟩ ⟨(121/416),0,(158090326556457353/125000000000000000),(1000000),(4)⟩
    b016_52_check rfl (b016_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_24 := job16.block.steps[24]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_53 : PairBlock :=
  ⟨.square (753/2600) (57923076923076923/200000000000000000) (1331883904026388657/1000000000000000000) (250073457718673987/250000000000000000),
   ⟨(31/80), (39/100), (1000000000000000001/1000000000000000000), (21/50), (140961/1000000), (10066319310018879/7812500000000000), (113310229993707/31250000000000000), 3, 20976967, (81664528020096923/500000000000000000), 20, [((31/160), (-346573590279972143/500000000000000000))]⟩,
   (753/2600), 700, (0)⟩

theorem b016_53_check : b016_53.check r 232 = true := by decide +kernel

theorem b016_53_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((57923076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331883904026388657/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((753/2600):ℚ)*ℓ)) (Real.exp (((753/2600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (753/2600) (598/5) (332970976006597164366794384019/250000000000000000000000000000) (9674664467611877735205327/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (753/2600) (598/5) (332970976006597164366794384019/250000000000000000000000000000) (9674664467611877735205327/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_24 :=
  LocalHeight.absolute pe context job16 s16_24 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(88596961236062469/500000000000000000),(1663032738685374217/500000000000000000),(3304395895579971/200000000000000000)⟩ ⟨(753/2600),0,(971370633575043271/1000000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_25 := job16.block.steps[25]'(by decide +kernel)
theorem s16_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_25 :=
  LocalHeight.absolute pe context job16 s16_25 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(38214186751129813/200000000000000000),(1663032738685374217/500000000000000000),(3563180951457989/200000000000000000)⟩ ⟨(753/2600),0,(252172590822694783/250000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_26 := job16.block.steps[26]'(by decide +kernel)
theorem s16_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_26 :=
  LocalHeight.absolute pe context job16 s16_26 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(20603472860080099/100000000000000000),(1663032738685374217/500000000000000000),(19211164300584929/1000000000000000000)⟩ ⟨(753/2600),0,(523721952171349211/500000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_27 := job16.block.steps[27]'(by decide +kernel)
theorem s16_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_27 :=
  LocalHeight.absolute pe context job16 s16_27 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(222170418886910717/1000000000000000000),(1663032738685374217/500000000000000000),(20715694140262651/1000000000000000000)⟩ ⟨(753/2600),0,(217537268655039083/200000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_28 := job16.block.steps[28]'(by decide +kernel)
theorem s16_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_28 :=
  LocalHeight.absolute pe context job16 s16_28 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(59892445515849653/250000000000000000),(1663032738685374217/500000000000000000),(11169025911142881/500000000000000000)⟩ ⟨(753/2600),0,(141184360379873023/125000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_29 := job16.block.steps[29]'(by decide +kernel)
theorem s16_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_29 :=
  LocalHeight.absolute pe context job16 s16_29 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(129165891583250927/500000000000000000),(1663032738685374217/500000000000000000),(4817493016034631/200000000000000000)⟩ ⟨(753/2600),0,(293217231075677589/250000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_30 := job16.block.steps[30]'(by decide +kernel)
theorem s16_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_30 :=
  LocalHeight.absolute pe context job16 s16_30 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(55712627543588961/200000000000000000),(1663032738685374217/500000000000000000),(1623367770062521/62500000000000000)⟩ ⟨(753/2600),0,(237876982400103/195312500000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_31 := job16.block.steps[31]'(by decide +kernel)
theorem s16_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_31 :=
  LocalHeight.absolute pe context job16 s16_31 b016_53 (753/2600) (250073457718673987/250000000000000000) ⟨(57923076923076923/200000000000000000),(1331883904026388657/1000000000000000000),(75094729676809683/250000000000000000),(1663032738685374217/500000000000000000),(1400401961093071/50000000000000000)⟩ ⟨(753/2600),0,(158090326556457353/125000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_32 := job16.block.steps[32]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_54 : PairBlock :=
  ⟨.square (773186966666666666666668007/2673585777777777777777782400) (9037335891432031/31250000000000000) (166485242594496247/125000000000000000) (250073457718673987/250000000000000000),
   ⟨(39/100), (19542063609/50000000000), (1000000000000000001/1000000000000000000), (21/50), (140751/1000000), (322030766849002473/250000000000000000), (3656411050332509/1000000000000000000), 3, 20456671, (40832293635160161/250000000000000000), 20, [((39/200), (-346573590279972143/500000000000000000))]⟩,
   (773186966666666666666668007/2673585777777777777777782400), 700, (0)⟩

theorem b016_54_check : b016_54.check r 232 = true := by decide +kernel

theorem b016_54_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((9037335891432031/31250000000000000):ℚ):ℝ)*ℓ + (((166485242594496247/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((773186966666666666666668007/2673585777777777777777782400):ℚ)*ℓ)) (Real.exp (((773186966666666666666668007/2673585777777777777777782400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (598/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (773186966666666666666668007/2673585777777777777777782400) (598/5) (41621310648624061760843975913/31250000000000000000000000000) (1229783791979413052008029/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (773186966666666666666668007/2673585777777777777777782400) (598/5) (41621310648624061760843975913/31250000000000000000000000000) (1229783791979413052008029/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_32 :=
  LocalHeight.absolute pe context job16 s16_32 b016_54 (773186966666666666666668007/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(9037335891432031/31250000000000000),(166485242594496247/125000000000000000),(13219993134406453/50000000000000000),(3330725553126077607/1000000000000000000),(12361187859385337/500000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(237312801934576569/200000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_33 := job16.block.steps[33]'(by decide +kernel)
theorem s16_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_33 :=
  LocalHeight.absolute pe context job16 s16_33 b016_54 (773186966666666666666668007/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(9037335891432031/31250000000000000),(166485242594496247/125000000000000000),(285106441258636149/1000000000000000000),(3330725553126077607/1000000000000000000),(1332925911718729/50000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(38504731118302303/31250000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_34 := job16.block.steps[34]'(by decide +kernel)
theorem s16_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_34 :=
  LocalHeight.absolute pe context job16 s16_34 b016_54 (773186966666666666666668007/2673585777777777777777782400) (250073457718673987/250000000000000000) ⟨(9037335891432031/31250000000000000),(166485242594496247/125000000000000000),(75094729676809683/250000000000000000),(3330725553126077607/1000000000000000000),(14043275988834019/500000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(158090326556457353/125000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
end ClosedCusp.Medium293Row230.Point8

namespace ClosedCusp.Medium293Row230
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
end ClosedCusp.Medium293Row230
