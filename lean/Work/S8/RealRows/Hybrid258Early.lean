import S8.RealRows.CouponBook258J2MixedAt0
import S8.RealRows.CouponBook258J2MixedAt2
import S8.RealRows.CouponBook258J2MixedAt4
import S8.RealRows.CouponBook258J2MixedAt6
import S8.RealRows.CouponBook258J2MixedAt8
import S8.RealRows.CouponBook258J3MixedAt0
import S8.RealRows.CouponBook258J3MixedAt2
import S8.RealRows.CouponBook258J3MixedAt6
import S8.RealRows.CouponBook258J4MixedAt0
import S8.RealRows.CouponBook258J4MixedAt10
import S8.RealRows.CouponBook258J4MixedAt12
import S8.RealRows.CouponBook258J4MixedAt14
import S8.RealRows.CouponBook258J4MixedAt16
import S8.RealRows.CouponBook258J4MixedAt18
import S8.RealRows.CouponBook258J4MixedAt2
import S8.RealRows.CouponBook258J4MixedAt20
import S8.RealRows.CouponBook258J4MixedAt22
import S8.RealRows.CouponBook258J4MixedAt24
import S8.RealRows.CouponBook258J4MixedAt26
import S8.RealRows.CouponBook258J4MixedAt28
import S8.RealRows.CouponBook258J4MixedAt30
import S8.RealRows.CouponBook258J4MixedAt32
import S8.RealRows.CouponBook258J4MixedAt34
import S8.RealRows.CouponBook258J4MixedAt36
import S8.RealRows.CouponBook258J4MixedAt38
import S8.RealRows.CouponBook258J4MixedAt4
import S8.RealRows.CouponBook258J4MixedAt40
import S8.RealRows.CouponBook258J4MixedAt42
import S8.RealRows.CouponBook258J4MixedAt44
import S8.RealRows.CouponBook258J4MixedAt46
import S8.RealRows.CouponBook258J4MixedAt6
import S8.RealRows.CouponBook258J4MixedAt8
import S8.RealRows.Dyadic258Prices000
import S8.RealRows.Dyadic258Prices001
import S8.RealRows.Dyadic258Prices002
import S8.RealRows.Dyadic258Prices003
import S8.RealRows.Dyadic258Prices004
import RowWheel
import S8.RealRows.Hybrid258Plan
import S8.RealRows.Tighter258Signed0
import S8.RealRows.Tighter258Signed16
import S8.RealRows.Tighter258Signed32
import S8.RealRows.Tighter258Signed48
import S8.RealRows.Tighter258Signed64
import S9High.Substep
namespace ClosedCusp.Hybrid258.Collected.Point0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s2_0 := job2.block.steps[0]'(by decide +kernel)
theorem s2_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_0 :=
  S8FlexTree.price_substep r job2 _ s2_0 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K0End1MixedD3.paid pe)
def s2_1 := job2.block.steps[1]'(by decide +kernel)
theorem s2_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_1 :=
  S8FlexTree.price_substep r job2 _ s2_1 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K0End1MixedD3.paid pe)
def s2_2 := job2.block.steps[2]'(by decide +kernel)
theorem s2_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_2 :=
  S8FlexTree.price_substep r job2 _ s2_2 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K2End3MixedD3.paid pe)
def s2_3 := job2.block.steps[3]'(by decide +kernel)
theorem s2_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_3 :=
  S8FlexTree.price_substep r job2 _ s2_3 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K2End3MixedD3.paid pe)
def s2_4 := job2.block.steps[4]'(by decide +kernel)
theorem s2_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_4 :=
  S8FlexTree.price_substep r job2 _ s2_4 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K4End5MixedD3.paid pe)
def s2_5 := job2.block.steps[5]'(by decide +kernel)
theorem s2_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_5 :=
  S8FlexTree.price_substep r job2 _ s2_5 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K4End5MixedD3.paid pe)
def s2_6 := job2.block.steps[6]'(by decide +kernel)
theorem s2_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_6 :=
  S8FlexTree.price_substep r job2 _ s2_6 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K6End7MixedD3.paid pe)
def s2_7 := job2.block.steps[7]'(by decide +kernel)
theorem s2_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_7 :=
  S8FlexTree.price_substep r job2 _ s2_7 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K6End7MixedD3.paid pe)
def s2_8 := job2.block.steps[8]'(by decide +kernel)
theorem s2_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_8 :=
  S8FlexTree.price_substep r job2 _ s2_8 context.adm context.deg (by decide +kernel) (GroupedCoupon258J2K8End8MixedD3.paid pe)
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
  S8FlexTree.price_substep r job3 _ s3_0 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K0End1MixedD3.paid pe)
def s3_1 := job3.block.steps[1]'(by decide +kernel)
theorem s3_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_1 :=
  S8FlexTree.price_substep r job3 _ s3_1 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K0End1MixedD3.paid pe)
def s3_2 := job3.block.steps[2]'(by decide +kernel)
theorem s3_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_2 :=
  S8FlexTree.price_substep r job3 _ s3_2 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K2End3MixedD3.paid pe)
def s3_3 := job3.block.steps[3]'(by decide +kernel)
theorem s3_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_3 :=
  S8FlexTree.price_substep r job3 _ s3_3 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K2End3MixedD3.paid pe)
def s3_4 := job3.block.steps[4]'(by decide +kernel)
theorem s3_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_4 :=
  S8FlexTree.price_substep r job3 _ s3_4 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K4End5MixedD3.paid pe)
def s3_5 := job3.block.steps[5]'(by decide +kernel)
theorem s3_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_5 :=
  S8FlexTree.price_substep r job3 _ s3_5 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K4End5MixedD3.paid pe)
def s3_6 := job3.block.steps[6]'(by decide +kernel)
theorem s3_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_6 :=
  S8FlexTree.price_substep r job3 _ s3_6 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K6End7MixedD3.paid pe)
def s3_7 := job3.block.steps[7]'(by decide +kernel)
theorem s3_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_7 :=
  S8FlexTree.price_substep r job3 _ s3_7 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K6End7MixedD3.paid pe)
def s3_8 := job3.block.steps[8]'(by decide +kernel)
theorem s3_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_8 :=
  S8FlexTree.price_substep r job3 _ s3_8 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K8End9MixedD3.paid pe)
def s3_9 := job3.block.steps[9]'(by decide +kernel)
theorem s3_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_9 :=
  S8FlexTree.price_substep r job3 _ s3_9 context.adm context.deg (by decide +kernel) (GroupedCoupon258J3K8End9MixedD3.paid pe)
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
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K0End1MixedD3.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K0End1MixedD3.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K2End3MixedD3.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K2End3MixedD3.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K4End5MixedD3.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K4End5MixedD3.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K6End7MixedD3.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K6End7MixedD3.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K8End9MixedD3.paid pe)
def s4_9 := job4.block.steps[9]'(by decide +kernel)
theorem s4_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_9 :=
  S8FlexTree.price_substep r job4 _ s4_9 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K8End9MixedD3.paid pe)
def s4_10 := job4.block.steps[10]'(by decide +kernel)
theorem s4_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_10 :=
  S8FlexTree.price_substep r job4 _ s4_10 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K10End11MixedD3.paid pe)
def s4_11 := job4.block.steps[11]'(by decide +kernel)
theorem s4_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_11 :=
  S8FlexTree.price_substep r job4 _ s4_11 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K10End11MixedD3.paid pe)
def s4_12 := job4.block.steps[12]'(by decide +kernel)
theorem s4_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_12 :=
  S8FlexTree.price_substep r job4 _ s4_12 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K12End13MixedD3.paid pe)
def s4_13 := job4.block.steps[13]'(by decide +kernel)
theorem s4_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_13 :=
  S8FlexTree.price_substep r job4 _ s4_13 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K12End13MixedD3.paid pe)
def s4_14 := job4.block.steps[14]'(by decide +kernel)
theorem s4_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_14 :=
  S8FlexTree.price_substep r job4 _ s4_14 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K14End15MixedD3.paid pe)
def s4_15 := job4.block.steps[15]'(by decide +kernel)
theorem s4_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_15 :=
  S8FlexTree.price_substep r job4 _ s4_15 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K14End15MixedD3.paid pe)
def s4_16 := job4.block.steps[16]'(by decide +kernel)
theorem s4_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_16 :=
  S8FlexTree.price_substep r job4 _ s4_16 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K16End17MixedD3.paid pe)
def s4_17 := job4.block.steps[17]'(by decide +kernel)
theorem s4_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_17 :=
  S8FlexTree.price_substep r job4 _ s4_17 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K16End17MixedD3.paid pe)
def s4_18 := job4.block.steps[18]'(by decide +kernel)
theorem s4_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_18 :=
  S8FlexTree.price_substep r job4 _ s4_18 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K18End19MixedD3.paid pe)
def s4_19 := job4.block.steps[19]'(by decide +kernel)
theorem s4_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_19 :=
  S8FlexTree.price_substep r job4 _ s4_19 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K18End19MixedD3.paid pe)
def s4_20 := job4.block.steps[20]'(by decide +kernel)
theorem s4_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_20 :=
  S8FlexTree.price_substep r job4 _ s4_20 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K20End21MixedD3.paid pe)
def s4_21 := job4.block.steps[21]'(by decide +kernel)
theorem s4_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_21 :=
  S8FlexTree.price_substep r job4 _ s4_21 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K20End21MixedD3.paid pe)
def s4_22 := job4.block.steps[22]'(by decide +kernel)
theorem s4_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_22 :=
  S8FlexTree.price_substep r job4 _ s4_22 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K22End23MixedD3.paid pe)
def s4_23 := job4.block.steps[23]'(by decide +kernel)
theorem s4_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_23 :=
  S8FlexTree.price_substep r job4 _ s4_23 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K22End23MixedD3.paid pe)
def s4_24 := job4.block.steps[24]'(by decide +kernel)
theorem s4_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_24 :=
  S8FlexTree.price_substep r job4 _ s4_24 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K24End25MixedD3.paid pe)
def s4_25 := job4.block.steps[25]'(by decide +kernel)
theorem s4_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_25 :=
  S8FlexTree.price_substep r job4 _ s4_25 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K24End25MixedD3.paid pe)
def s4_26 := job4.block.steps[26]'(by decide +kernel)
theorem s4_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_26 :=
  S8FlexTree.price_substep r job4 _ s4_26 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K26End27MixedD3.paid pe)
def s4_27 := job4.block.steps[27]'(by decide +kernel)
theorem s4_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_27 :=
  S8FlexTree.price_substep r job4 _ s4_27 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K26End27MixedD3.paid pe)
def s4_28 := job4.block.steps[28]'(by decide +kernel)
theorem s4_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_28 :=
  S8FlexTree.price_substep r job4 _ s4_28 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K28End29MixedD3.paid pe)
def s4_29 := job4.block.steps[29]'(by decide +kernel)
theorem s4_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_29 :=
  S8FlexTree.price_substep r job4 _ s4_29 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K28End29MixedD3.paid pe)
def s4_30 := job4.block.steps[30]'(by decide +kernel)
theorem s4_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_30 :=
  S8FlexTree.price_substep r job4 _ s4_30 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K30End31MixedD3.paid pe)
def s4_31 := job4.block.steps[31]'(by decide +kernel)
theorem s4_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_31 :=
  S8FlexTree.price_substep r job4 _ s4_31 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K30End31MixedD3.paid pe)
def s4_32 := job4.block.steps[32]'(by decide +kernel)
theorem s4_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_32 :=
  S8FlexTree.price_substep r job4 _ s4_32 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K32End33MixedD3.paid pe)
def s4_33 := job4.block.steps[33]'(by decide +kernel)
theorem s4_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_33 :=
  S8FlexTree.price_substep r job4 _ s4_33 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K32End33MixedD3.paid pe)
def s4_34 := job4.block.steps[34]'(by decide +kernel)
theorem s4_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_34 :=
  S8FlexTree.price_substep r job4 _ s4_34 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K34End35MixedD3.paid pe)
def s4_35 := job4.block.steps[35]'(by decide +kernel)
theorem s4_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_35 :=
  S8FlexTree.price_substep r job4 _ s4_35 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K34End35MixedD3.paid pe)
def s4_36 := job4.block.steps[36]'(by decide +kernel)
theorem s4_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_36 :=
  S8FlexTree.price_substep r job4 _ s4_36 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K36End37MixedD3.paid pe)
def s4_37 := job4.block.steps[37]'(by decide +kernel)
theorem s4_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_37 :=
  S8FlexTree.price_substep r job4 _ s4_37 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K36End37MixedD3.paid pe)
def s4_38 := job4.block.steps[38]'(by decide +kernel)
theorem s4_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_38 :=
  S8FlexTree.price_substep r job4 _ s4_38 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K38End39MixedD3.paid pe)
def s4_39 := job4.block.steps[39]'(by decide +kernel)
theorem s4_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_39 :=
  S8FlexTree.price_substep r job4 _ s4_39 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K38End39MixedD3.paid pe)
def s4_40 := job4.block.steps[40]'(by decide +kernel)
theorem s4_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_40 :=
  S8FlexTree.price_substep r job4 _ s4_40 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K40End41MixedD3.paid pe)
def s4_41 := job4.block.steps[41]'(by decide +kernel)
theorem s4_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_41 :=
  S8FlexTree.price_substep r job4 _ s4_41 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K40End41MixedD3.paid pe)
def s4_42 := job4.block.steps[42]'(by decide +kernel)
theorem s4_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_42 :=
  S8FlexTree.price_substep r job4 _ s4_42 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K42End43MixedD3.paid pe)
def s4_43 := job4.block.steps[43]'(by decide +kernel)
theorem s4_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_43 :=
  S8FlexTree.price_substep r job4 _ s4_43 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K42End43MixedD3.paid pe)
def s4_44 := job4.block.steps[44]'(by decide +kernel)
theorem s4_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_44 :=
  S8FlexTree.price_substep r job4 _ s4_44 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K44End45MixedD3.paid pe)
def s4_45 := job4.block.steps[45]'(by decide +kernel)
theorem s4_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_45 :=
  S8FlexTree.price_substep r job4 _ s4_45 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K44End45MixedD3.paid pe)
def s4_46 := job4.block.steps[46]'(by decide +kernel)
theorem s4_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_46 :=
  S8FlexTree.price_substep r job4 _ s4_46 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K46End47MixedD3.paid pe)
def s4_47 := job4.block.steps[47]'(by decide +kernel)
theorem s4_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_47 :=
  S8FlexTree.price_substep r job4 _ s4_47 context.adm context.deg (by decide +kernel) (GroupedCoupon258J4K46End47MixedD3.paid pe)
def s4_48 := job4.block.steps[48]'(by decide +kernel)
theorem s4_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_48 :=
  S8FlexTree.price_substep r job4 _ s4_48 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K48End49D3.paid pe)
def s4_49 := job4.block.steps[49]'(by decide +kernel)
theorem s4_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_49 :=
  S8FlexTree.price_substep r job4 _ s4_49 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K48End49D3.paid pe)
def s4_50 := job4.block.steps[50]'(by decide +kernel)
theorem s4_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_50 :=
  S8FlexTree.price_substep r job4 _ s4_50 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K50End51D3.paid pe)
def s4_51 := job4.block.steps[51]'(by decide +kernel)
theorem s4_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_51 :=
  S8FlexTree.price_substep r job4 _ s4_51 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K50End51D3.paid pe)
def s4_52 := job4.block.steps[52]'(by decide +kernel)
theorem s4_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_52 :=
  S8FlexTree.price_substep r job4 _ s4_52 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K52End53D3.paid pe)
def s4_53 := job4.block.steps[53]'(by decide +kernel)
theorem s4_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_53 :=
  S8FlexTree.price_substep r job4 _ s4_53 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K52End53D3.paid pe)
def s4_54 := job4.block.steps[54]'(by decide +kernel)
theorem s4_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_54 :=
  S8FlexTree.price_substep r job4 _ s4_54 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K54End55D3.paid pe)
def s4_55 := job4.block.steps[55]'(by decide +kernel)
theorem s4_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_55 :=
  S8FlexTree.price_substep r job4 _ s4_55 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K54End55D3.paid pe)
def s4_56 := job4.block.steps[56]'(by decide +kernel)
theorem s4_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_56 :=
  S8FlexTree.price_substep r job4 _ s4_56 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K56End57D3.paid pe)
def s4_57 := job4.block.steps[57]'(by decide +kernel)
theorem s4_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_57 :=
  S8FlexTree.price_substep r job4 _ s4_57 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K56End57D3.paid pe)
def s4_58 := job4.block.steps[58]'(by decide +kernel)
theorem s4_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_58 :=
  S8FlexTree.price_substep r job4 _ s4_58 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K58End59D3.paid pe)
def s4_59 := job4.block.steps[59]'(by decide +kernel)
theorem s4_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_59 :=
  S8FlexTree.price_substep r job4 _ s4_59 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ4K58End59D3.paid pe)
def s4_60 := job4.block.steps[60]'(by decide +kernel)
theorem s4_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_60 :=
  S8FlexTree.price_substep r job4 _ s4_60 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J4K60.paid pe)
def s4_61 := job4.block.steps[61]'(by decide +kernel)
theorem s4_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_61 :=
  S8FlexTree.price_substep r job4 _ s4_61 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J4K60.paid pe)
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
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K0.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K0.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K2End3D3.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K2End3D3.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K4.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K4.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K6End7D3.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K6End7D3.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K8.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K8.paid pe)
def s5_10 := job5.block.steps[10]'(by decide +kernel)
theorem s5_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_10 :=
  S8FlexTree.price_substep r job5 _ s5_10 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K10End11D3.paid pe)
def s5_11 := job5.block.steps[11]'(by decide +kernel)
theorem s5_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_11 :=
  S8FlexTree.price_substep r job5 _ s5_11 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K10End11D3.paid pe)
def s5_12 := job5.block.steps[12]'(by decide +kernel)
theorem s5_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_12 :=
  S8FlexTree.price_substep r job5 _ s5_12 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K12.paid pe)
def s5_13 := job5.block.steps[13]'(by decide +kernel)
theorem s5_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_13 :=
  S8FlexTree.price_substep r job5 _ s5_13 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K12.paid pe)
def s5_14 := job5.block.steps[14]'(by decide +kernel)
theorem s5_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_14 :=
  S8FlexTree.price_substep r job5 _ s5_14 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K14End15D3.paid pe)
def s5_15 := job5.block.steps[15]'(by decide +kernel)
theorem s5_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_15 :=
  S8FlexTree.price_substep r job5 _ s5_15 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K14End15D3.paid pe)
def s5_16 := job5.block.steps[16]'(by decide +kernel)
theorem s5_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_16 :=
  S8FlexTree.price_substep r job5 _ s5_16 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K16.paid pe)
def s5_17 := job5.block.steps[17]'(by decide +kernel)
theorem s5_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_17 :=
  S8FlexTree.price_substep r job5 _ s5_17 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K16.paid pe)
def s5_18 := job5.block.steps[18]'(by decide +kernel)
theorem s5_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_18 :=
  S8FlexTree.price_substep r job5 _ s5_18 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K18End19D3.paid pe)
def s5_19 := job5.block.steps[19]'(by decide +kernel)
theorem s5_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_19 :=
  S8FlexTree.price_substep r job5 _ s5_19 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K18End19D3.paid pe)
def s5_20 := job5.block.steps[20]'(by decide +kernel)
theorem s5_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_20 :=
  S8FlexTree.price_substep r job5 _ s5_20 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K20.paid pe)
def s5_21 := job5.block.steps[21]'(by decide +kernel)
theorem s5_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_21 :=
  S8FlexTree.price_substep r job5 _ s5_21 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K20.paid pe)
def s5_22 := job5.block.steps[22]'(by decide +kernel)
theorem s5_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_22 :=
  S8FlexTree.price_substep r job5 _ s5_22 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K22End23D3.paid pe)
def s5_23 := job5.block.steps[23]'(by decide +kernel)
theorem s5_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_23 :=
  S8FlexTree.price_substep r job5 _ s5_23 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K22End23D3.paid pe)
def s5_24 := job5.block.steps[24]'(by decide +kernel)
theorem s5_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_24 :=
  S8FlexTree.price_substep r job5 _ s5_24 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K24.paid pe)
def s5_25 := job5.block.steps[25]'(by decide +kernel)
theorem s5_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_25 :=
  S8FlexTree.price_substep r job5 _ s5_25 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J5K24.paid pe)
def s5_26 := job5.block.steps[26]'(by decide +kernel)
theorem s5_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_26 :=
  S8FlexTree.price_substep r job5 _ s5_26 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K26End27D3.paid pe)
def s5_27 := job5.block.steps[27]'(by decide +kernel)
theorem s5_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_27 :=
  S8FlexTree.price_substep r job5 _ s5_27 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K26End27D3.paid pe)
def s5_28 := job5.block.steps[28]'(by decide +kernel)
theorem s5_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_28 :=
  S8FlexTree.price_substep r job5 _ s5_28 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K28End29D3.paid pe)
def s5_29 := job5.block.steps[29]'(by decide +kernel)
theorem s5_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_29 :=
  S8FlexTree.price_substep r job5 _ s5_29 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K28End29D3.paid pe)
def s5_30 := job5.block.steps[30]'(by decide +kernel)
theorem s5_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_30 :=
  S8FlexTree.price_substep r job5 _ s5_30 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K30End31D3.paid pe)
def s5_31 := job5.block.steps[31]'(by decide +kernel)
theorem s5_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_31 :=
  S8FlexTree.price_substep r job5 _ s5_31 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K30End31D3.paid pe)
def s5_32 := job5.block.steps[32]'(by decide +kernel)
theorem s5_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_32 :=
  S8FlexTree.price_substep r job5 _ s5_32 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K32End33D3.paid pe)
def s5_33 := job5.block.steps[33]'(by decide +kernel)
theorem s5_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_33 :=
  S8FlexTree.price_substep r job5 _ s5_33 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K32End33D3.paid pe)
def s5_34 := job5.block.steps[34]'(by decide +kernel)
theorem s5_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_34 :=
  S8FlexTree.price_substep r job5 _ s5_34 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K34End35D3.paid pe)
def s5_35 := job5.block.steps[35]'(by decide +kernel)
theorem s5_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_35 :=
  S8FlexTree.price_substep r job5 _ s5_35 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K34End35D3.paid pe)
def s5_36 := job5.block.steps[36]'(by decide +kernel)
theorem s5_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_36 :=
  S8FlexTree.price_substep r job5 _ s5_36 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K36End41D2.paid pe)
def s5_37 := job5.block.steps[37]'(by decide +kernel)
theorem s5_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_37 :=
  S8FlexTree.price_substep r job5 _ s5_37 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K36End41D2.paid pe)
def s5_38 := job5.block.steps[38]'(by decide +kernel)
theorem s5_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_38 :=
  S8FlexTree.price_substep r job5 _ s5_38 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K38End39D3.paid pe)
def s5_39 := job5.block.steps[39]'(by decide +kernel)
theorem s5_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_39 :=
  S8FlexTree.price_substep r job5 _ s5_39 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K38End39D3.paid pe)
def s5_40 := job5.block.steps[40]'(by decide +kernel)
theorem s5_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_40 :=
  S8FlexTree.price_substep r job5 _ s5_40 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K40End41D3.paid pe)
def s5_41 := job5.block.steps[41]'(by decide +kernel)
theorem s5_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_41 :=
  S8FlexTree.price_substep r job5 _ s5_41 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K40End41D3.paid pe)
def s5_42 := job5.block.steps[42]'(by decide +kernel)
theorem s5_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_42 :=
  S8FlexTree.price_substep r job5 _ s5_42 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K42End43D3.paid pe)
def s5_43 := job5.block.steps[43]'(by decide +kernel)
theorem s5_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_43 :=
  S8FlexTree.price_substep r job5 _ s5_43 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ5K42End43D3.paid pe)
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
  S8FlexTree.price_substep r job6 _ s6_0 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K0.paid pe)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K0.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K2End3D3.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K2End3D3.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K4End5D3.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K4End5D3.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K6End7D3.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K6End7D3.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K8End9D3.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K8End9D3.paid pe)
def s6_10 := job6.block.steps[10]'(by decide +kernel)
theorem s6_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_10 :=
  S8FlexTree.price_substep r job6 _ s6_10 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K10End11D3.paid pe)
def s6_11 := job6.block.steps[11]'(by decide +kernel)
theorem s6_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_11 :=
  S8FlexTree.price_substep r job6 _ s6_11 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K10End11D3.paid pe)
def s6_12 := job6.block.steps[12]'(by decide +kernel)
theorem s6_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_12 :=
  S8FlexTree.price_substep r job6 _ s6_12 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K12End13D3.paid pe)
def s6_13 := job6.block.steps[13]'(by decide +kernel)
theorem s6_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_13 :=
  S8FlexTree.price_substep r job6 _ s6_13 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K12End13D3.paid pe)
def s6_14 := job6.block.steps[14]'(by decide +kernel)
theorem s6_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_14 :=
  S8FlexTree.price_substep r job6 _ s6_14 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K14End15D3.paid pe)
def s6_15 := job6.block.steps[15]'(by decide +kernel)
theorem s6_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_15 :=
  S8FlexTree.price_substep r job6 _ s6_15 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K14End15D3.paid pe)
def s6_16 := job6.block.steps[16]'(by decide +kernel)
theorem s6_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_16 :=
  S8FlexTree.price_substep r job6 _ s6_16 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K16End17D3.paid pe)
def s6_17 := job6.block.steps[17]'(by decide +kernel)
theorem s6_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_17 :=
  S8FlexTree.price_substep r job6 _ s6_17 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K16End17D3.paid pe)
def s6_18 := job6.block.steps[18]'(by decide +kernel)
theorem s6_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_18 :=
  S8FlexTree.price_substep r job6 _ s6_18 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K18End19D3.paid pe)
def s6_19 := job6.block.steps[19]'(by decide +kernel)
theorem s6_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_19 :=
  S8FlexTree.price_substep r job6 _ s6_19 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K18End19D3.paid pe)
def s6_20 := job6.block.steps[20]'(by decide +kernel)
theorem s6_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_20 :=
  S8FlexTree.price_substep r job6 _ s6_20 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K20End21D3.paid pe)
def s6_21 := job6.block.steps[21]'(by decide +kernel)
theorem s6_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_21 :=
  S8FlexTree.price_substep r job6 _ s6_21 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K20End21D3.paid pe)
def s6_22 := job6.block.steps[22]'(by decide +kernel)
theorem s6_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_22 :=
  S8FlexTree.price_substep r job6 _ s6_22 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K22End23D3.paid pe)
def s6_23 := job6.block.steps[23]'(by decide +kernel)
theorem s6_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_23 :=
  S8FlexTree.price_substep r job6 _ s6_23 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K22End23D3.paid pe)
def s6_24 := job6.block.steps[24]'(by decide +kernel)
theorem s6_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_24 :=
  S8FlexTree.price_substep r job6 _ s6_24 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K24End25D3.paid pe)
def s6_25 := job6.block.steps[25]'(by decide +kernel)
theorem s6_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_25 :=
  S8FlexTree.price_substep r job6 _ s6_25 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K24End25D3.paid pe)
def s6_26 := job6.block.steps[26]'(by decide +kernel)
theorem s6_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_26 :=
  S8FlexTree.price_substep r job6 _ s6_26 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K26.paid pe)
def s6_27 := job6.block.steps[27]'(by decide +kernel)
theorem s6_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_27 :=
  S8FlexTree.price_substep r job6 _ s6_27 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K26.paid pe)
def s6_28 := job6.block.steps[28]'(by decide +kernel)
theorem s6_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_28 :=
  S8FlexTree.price_substep r job6 _ s6_28 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K28.paid pe)
def s6_29 := job6.block.steps[29]'(by decide +kernel)
theorem s6_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_29 :=
  S8FlexTree.price_substep r job6 _ s6_29 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K28.paid pe)
def s6_30 := job6.block.steps[30]'(by decide +kernel)
theorem s6_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_30 :=
  S8FlexTree.price_substep r job6 _ s6_30 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K30End31D3.paid pe)
def s6_31 := job6.block.steps[31]'(by decide +kernel)
theorem s6_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_31 :=
  S8FlexTree.price_substep r job6 _ s6_31 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K30End31D3.paid pe)
def s6_32 := job6.block.steps[32]'(by decide +kernel)
theorem s6_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_32 :=
  S8FlexTree.price_substep r job6 _ s6_32 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K32End33D3.paid pe)
def s6_33 := job6.block.steps[33]'(by decide +kernel)
theorem s6_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_33 :=
  S8FlexTree.price_substep r job6 _ s6_33 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ6K32End33D3.paid pe)
def s6_34 := job6.block.steps[34]'(by decide +kernel)
theorem s6_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_34 :=
  S8FlexTree.price_substep r job6 _ s6_34 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K34.paid pe)
def s6_35 := job6.block.steps[35]'(by decide +kernel)
theorem s6_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_35 :=
  S8FlexTree.price_substep r job6 _ s6_35 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J6K34.paid pe)
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job6.block.steps, PrimeHeightJob r job6 s := by
  intro s hs
  change s∈[s6_0,s6_1,s6_2,s6_3,s6_4,s6_5,s6_6,s6_7,s6_8,s6_9,s6_10,s6_11,s6_12,s6_13,s6_14,s6_15,s6_16,s6_17,s6_18,s6_19,s6_20,s6_21,s6_22,s6_23,s6_24,s6_25,s6_26,s6_27,s6_28,s6_29,s6_30,s6_31,s6_32,s6_33,s6_34,s6_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact s6_35_paid pe
#print axioms paid6
def s7_0 := job7.block.steps[0]'(by decide +kernel)
theorem s7_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_0 :=
  S8FlexTree.price_substep r job7 _ s7_0 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K0.paid pe)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K0.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ7K4End5D3.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (Dyadic258PriceJ7K4End5D3.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K6.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K6.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K8.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K8.paid pe)
def s7_10 := job7.block.steps[10]'(by decide +kernel)
theorem s7_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_10 :=
  S8FlexTree.price_substep r job7 _ s7_10 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K10.paid pe)
def s7_11 := job7.block.steps[11]'(by decide +kernel)
theorem s7_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_11 :=
  S8FlexTree.price_substep r job7 _ s7_11 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K10.paid pe)
def s7_12 := job7.block.steps[12]'(by decide +kernel)
theorem s7_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_12 :=
  S8FlexTree.price_substep r job7 _ s7_12 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K12.paid pe)
def s7_13 := job7.block.steps[13]'(by decide +kernel)
theorem s7_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_13 :=
  S8FlexTree.price_substep r job7 _ s7_13 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K12.paid pe)
def s7_14 := job7.block.steps[14]'(by decide +kernel)
theorem s7_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_14 :=
  S8FlexTree.price_substep r job7 _ s7_14 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K14.paid pe)
def s7_15 := job7.block.steps[15]'(by decide +kernel)
theorem s7_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_15 :=
  S8FlexTree.price_substep r job7 _ s7_15 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K14.paid pe)
def s7_16 := job7.block.steps[16]'(by decide +kernel)
theorem s7_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_16 :=
  S8FlexTree.price_substep r job7 _ s7_16 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K16.paid pe)
def s7_17 := job7.block.steps[17]'(by decide +kernel)
theorem s7_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_17 :=
  S8FlexTree.price_substep r job7 _ s7_17 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K16.paid pe)
def s7_18 := job7.block.steps[18]'(by decide +kernel)
theorem s7_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_18 :=
  S8FlexTree.price_substep r job7 _ s7_18 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K18.paid pe)
def s7_19 := job7.block.steps[19]'(by decide +kernel)
theorem s7_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_19 :=
  S8FlexTree.price_substep r job7 _ s7_19 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K18.paid pe)
def s7_20 := job7.block.steps[20]'(by decide +kernel)
theorem s7_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_20 :=
  S8FlexTree.price_substep r job7 _ s7_20 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K20.paid pe)
def s7_21 := job7.block.steps[21]'(by decide +kernel)
theorem s7_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_21 :=
  S8FlexTree.price_substep r job7 _ s7_21 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K20.paid pe)
def s7_22 := job7.block.steps[22]'(by decide +kernel)
theorem s7_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_22 :=
  S8FlexTree.price_substep r job7 _ s7_22 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K22.paid pe)
def s7_23 := job7.block.steps[23]'(by decide +kernel)
theorem s7_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_23 :=
  S8FlexTree.price_substep r job7 _ s7_23 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K22.paid pe)
def s7_24 := job7.block.steps[24]'(by decide +kernel)
theorem s7_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_24 :=
  S8FlexTree.price_substep r job7 _ s7_24 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K24.paid pe)
def s7_25 := job7.block.steps[25]'(by decide +kernel)
theorem s7_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_25 :=
  S8FlexTree.price_substep r job7 _ s7_25 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K24.paid pe)
def s7_26 := job7.block.steps[26]'(by decide +kernel)
theorem s7_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_26 :=
  S8FlexTree.price_substep r job7 _ s7_26 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K26.paid pe)
def s7_27 := job7.block.steps[27]'(by decide +kernel)
theorem s7_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_27 :=
  S8FlexTree.price_substep r job7 _ s7_27 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K26.paid pe)
def s7_28 := job7.block.steps[28]'(by decide +kernel)
theorem s7_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_28 :=
  S8FlexTree.price_substep r job7 _ s7_28 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K28.paid pe)
def s7_29 := job7.block.steps[29]'(by decide +kernel)
theorem s7_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_29 :=
  S8FlexTree.price_substep r job7 _ s7_29 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K28.paid pe)
def s7_30 := job7.block.steps[30]'(by decide +kernel)
theorem s7_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_30 :=
  S8FlexTree.price_substep r job7 _ s7_30 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K30.paid pe)
def s7_31 := job7.block.steps[31]'(by decide +kernel)
theorem s7_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_31 :=
  S8FlexTree.price_substep r job7 _ s7_31 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K30.paid pe)
def s7_32 := job7.block.steps[32]'(by decide +kernel)
theorem s7_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_32 :=
  S8FlexTree.price_substep r job7 _ s7_32 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K32.paid pe)
def s7_33 := job7.block.steps[33]'(by decide +kernel)
theorem s7_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_33 :=
  S8FlexTree.price_substep r job7 _ s7_33 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K32.paid pe)
def s7_34 := job7.block.steps[34]'(by decide +kernel)
theorem s7_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_34 :=
  S8FlexTree.price_substep r job7 _ s7_34 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K34.paid pe)
def s7_35 := job7.block.steps[35]'(by decide +kernel)
theorem s7_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_35 :=
  S8FlexTree.price_substep r job7 _ s7_35 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J7K34.paid pe)
def s7_36 := job7.block.steps[36]'(by decide +kernel)
/-- plan block 7 (absolute), plan cells all; engine pair fee 0.0664825284, Lean charge ≤ 0.0664825284. -/
def b007_0 : PairBlock :=
  ⟨.square (676789105833333333333334505099/1924981760000000000000003328000) (21029684135684659/62500000000000000) (437929209254096397/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(258333333333/1000000000000), (64593571569/250000000000), (125000000000000111/125000000000000000), (21/50), (44483/200000), (332856300538364229/250000000000000000), (47899820545257/1000000000000000000), 4, 9099097966701, (81678534997005419/500000000000000000), 20, [((67177/250000), (19687273737656487/500000000000000000)), ((144729/500000), (56879734042053113/500000000000000000)), ((310207/1000000), (5718408621571189/31250000000000000))]⟩,
   (31/120), 700, (66482528420785117/1000000000000000000)⟩

theorem b007_0_check : b007_0.check r 265 = true := by decide +kernel

def b007_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1540962392625838783271/5000000000000000000000), (21/50), (1000000000000000887609304612663/1000000000000000000000000000000), (332999554531219624645526456487/250000000000000000000000000000), (148489593458451491181171/1000000000000000000000000000000)⟩
theorem b007_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((21029684135684659/62500000000000000):ℚ):ℝ)*ℓ + (((437929209254096397/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((676789105833333333333334505099/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((31/120):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (676789105833333333333334505099/1924981760000000000000003328000) (31/120) (3354/25) b007_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (676789105833333333333334505099/1924981760000000000000003328000) (31/120) (3354/25) b007_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((21029684135684659/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (676789105833333333333334505099/1924981760000000000000003328000) (31/120) (3354/25) b007_0_w := by decide +kernel
  have ed : ((437929209254096397/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (676789105833333333333334505099/1924981760000000000000003328000) (31/120) (3354/25) b007_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s7_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_36 :=
  LocalHeight.absolute pe context job7 s7_36 b007_0 (676789105833333333333334505099/1924981760000000000000003328000) (25006104066794833/25000000000000000) ⟨(21029684135684659/62500000000000000),(437929209254096397/500000000000000000),(27253372884676443/500000000000000000),(364611179689668059/125000000000000000),(3546961728974581/1000000000000000000)⟩ ⟨(676789105833333333333334505099/1924981760000000000000003328000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b007_0_check rfl (b007_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job7.block.steps, PrimeHeightJob r job7 s := by
  intro s hs
  change s∈[s7_0,s7_1,s7_2,s7_3,s7_4,s7_5,s7_6,s7_7,s7_8,s7_9,s7_10,s7_11,s7_12,s7_13,s7_14,s7_15,s7_16,s7_17,s7_18,s7_19,s7_20,s7_21,s7_22,s7_23,s7_24,s7_25,s7_26,s7_27,s7_28,s7_29,s7_30,s7_31,s7_32,s7_33,s7_34,s7_35,s7_36] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact s7_36_paid pe
#print axioms paid7
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K0.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K0.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K4.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K4.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K6.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K6.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K8.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K8.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K10.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K10.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K12End13D3.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K12End13D3.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K14.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K14.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K12End17D2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K12End17D2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K18.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K18.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K18.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K18.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K18.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K18.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K24.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K24.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K24.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K24.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K24.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K24.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K30.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K30.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K30.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K30.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  S8FlexTree.price_substep r job8 _ s8_34 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J8K30.paid pe)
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
def s9_0 := job9.block.steps[0]'(by decide +kernel)
theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K0.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K0.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K0.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K0.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K0.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K0.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K6.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K6.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K6.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K6.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K6.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K6.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K12.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K12.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K12.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K12.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K12.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K12.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K18.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K18.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K18.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K18.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K18.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K18.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K24.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K24.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K24.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K24.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K24.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K24.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  S8FlexTree.price_substep r job9 _ s9_30 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K30.paid pe)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  S8FlexTree.price_substep r job9 _ s9_31 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K30.paid pe)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  S8FlexTree.price_substep r job9 _ s9_32 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K30.paid pe)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  S8FlexTree.price_substep r job9 _ s9_33 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K30.paid pe)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  S8FlexTree.price_substep r job9 _ s9_34 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K30.paid pe)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  S8FlexTree.price_substep r job9 _ s9_35 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K30.paid pe)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  S8FlexTree.price_substep r job9 _ s9_36 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K36.paid pe)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  S8FlexTree.price_substep r job9 _ s9_37 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K36.paid pe)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  S8FlexTree.price_substep r job9 _ s9_38 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K36.paid pe)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  S8FlexTree.price_substep r job9 _ s9_39 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K36.paid pe)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  S8FlexTree.price_substep r job9 _ s9_40 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K36.paid pe)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  S8FlexTree.price_substep r job9 _ s9_41 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K36.paid pe)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  S8FlexTree.price_substep r job9 _ s9_42 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K42.paid pe)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  S8FlexTree.price_substep r job9 _ s9_43 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J9K42.paid pe)
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job9.block.steps, PrimeHeightJob r job9 s := by
  intro s hs
  change s∈[s9_0,s9_1,s9_2,s9_3,s9_4,s9_5,s9_6,s9_7,s9_8,s9_9,s9_10,s9_11,s9_12,s9_13,s9_14,s9_15,s9_16,s9_17,s9_18,s9_19,s9_20,s9_21,s9_22,s9_23,s9_24,s9_25,s9_26,s9_27,s9_28,s9_29,s9_30,s9_31,s9_32,s9_33,s9_34,s9_35,s9_36,s9_37,s9_38,s9_39,s9_40,s9_41,s9_42,s9_43] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms paid9
end
end ClosedCusp.Hybrid258.Collected.Point0

namespace ClosedCusp.Hybrid258.Collected.Point8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s10_0 := job10.block.steps[0]'(by decide +kernel)
theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  S8FlexTree.price_substep r job10 _ s10_0 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K0.paid pe)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K0.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K0.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K0.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K0.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K0.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K6.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K6.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K6.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K6.paid pe)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  S8FlexTree.price_substep r job10 _ s10_10 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K6.paid pe)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  S8FlexTree.price_substep r job10 _ s10_11 context.adm context.deg (by decide +kernel) (Tighter258.Signed.J10K6.paid pe)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0288607061, Lean charge ≤ 0.0288607061. -/
def b010_0 : PairBlock :=
  ⟨.square (141/416) (83591264125310817/250000000000000000) (54095932240713559/50000000000000000) (25006104066794833/25000000000000000),
   ⟨(229/800), (23/80), (1000000000000000021/1000000000000000000), (21/50), (96947/500000), (166242753186958341/125000000000000000), (85748937680553/500000000000000000), 4, 198254825967, (20419633809541869/125000000000000000), 20, [((57909/200000), (2861292619874939/250000000000000000)), ((59227/200000), (16974938281664559/500000000000000000)), ((75681/250000), (27977972219211289/500000000000000000))]⟩,
   (229/800), 700, (28860706079102173/1000000000000000000)⟩

theorem b010_0_check : b010_0.check r 265 = true := by decide +kernel

def b010_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (422410885576577845659/2500000000000000000000), (21/50), (125000000000000002621613930723/125000000000000000000000000000), (332999216024221098780634147539/250000000000000000000000000000), (261325259633739788617487/1000000000000000000000000000000)⟩
theorem b010_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83591264125310817/250000000000000000):ℚ):ℝ)*ℓ + (((54095932240713559/50000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((141/416):ℚ)*ℓ)) (Real.exp (((229/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (141/416) (229/800) (3354/25) b010_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (141/416) (229/800) (3354/25) b010_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83591264125310817/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (141/416) (229/800) (3354/25) b010_0_w := by decide +kernel
  have ed : ((54095932240713559/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (141/416) (229/800) (3354/25) b010_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  LocalHeight.absolute pe context job10 s10_12 b010_0 (141/416) (25006104066794833/25000000000000000) ⟨(83591264125310817/250000000000000000),(54095932240713559/50000000000000000),(62521507801405491/500000000000000000),(2922127418656482107/1000000000000000000),(4082163096200293/500000000000000000)⟩ ⟨(141/416),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_0_check rfl (b010_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  LocalHeight.absolute pe context job10 s10_13 b010_0 (141/416) (25006104066794833/25000000000000000) ⟨(83591264125310817/250000000000000000),(54095932240713559/50000000000000000),(6621634190395739/50000000000000000),(2922127418656482107/1000000000000000000),(4323406724999671/500000000000000000)⟩ ⟨(141/416),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_0_check rfl (b010_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  LocalHeight.absolute pe context job10 s10_14 b010_0 (141/416) (25006104066794833/25000000000000000) ⟨(83591264125310817/250000000000000000),(54095932240713559/50000000000000000),(70129529650326459/500000000000000000),(2922127418656482107/1000000000000000000),(9157814261351237/1000000000000000000)⟩ ⟨(141/416),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_0_check rfl (b010_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  LocalHeight.absolute pe context job10 s10_15 b010_0 (141/416) (25006104066794833/25000000000000000) ⟨(83591264125310817/250000000000000000),(54095932240713559/50000000000000000),(31465337941612837/200000000000000000),(2922127418656482107/1000000000000000000),(10272196390618343/1000000000000000000)⟩ ⟨(141/416),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_0_check rfl (b010_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0275161833, Lean charge ≤ 0.0275161833. -/
def b010_1 : PairBlock :=
  ⟨.square (7037/20800) (10439664163947537/31250000000000000) (545549553844644369/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(23/80), (231/800), (500000000000000009/500000000000000000), (21/50), (48161/250000), (33245592714276321/25000000000000000), (18135761907893/100000000000000000), 4, 167645763561, (163357070566360053/1000000000000000000), 20, [((145241/500000), (1289844000072281/125000000000000000)), ((296447/1000000), (30645590114388101/1000000000000000000)), ((75603/250000), (6320933227540647/125000000000000000))]⟩,
   (23/80), 700, (13758091658032269/500000000000000000)⟩

theorem b010_1_check : b010_1.check r 265 = true := by decide +kernel

def b010_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (813806875109446779387/5000000000000000000000), (21/50), (1000000000000000017734850772439/1000000000000000000000000000000), (332999193803003144666526711483/250000000000000000000000000000), (268732332285111157762839/1000000000000000000000000000000)⟩
theorem b010_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((10439664163947537/31250000000000000):ℚ):ℝ)*ℓ + (((545549553844644369/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7037/20800):ℚ)*ℓ)) (Real.exp (((23/80):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (7037/20800) (23/80) (3354/25) b010_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (7037/20800) (23/80) (3354/25) b010_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((10439664163947537/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (7037/20800) (23/80) (3354/25) b010_1_w := by decide +kernel
  have ed : ((545549553844644369/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (7037/20800) (23/80) (3354/25) b010_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  LocalHeight.absolute pe context job10 s10_16 b010_1 (7037/20800) (25006104066794833/25000000000000000) ⟨(10439664163947537/31250000000000000),(545549553844644369/500000000000000000),(62521507801405491/500000000000000000),(2924085672579979561/1000000000000000000),(817517926860843/100000000000000000)⟩ ⟨(7037/20800),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_1_check rfl (b010_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  LocalHeight.absolute pe context job10 s10_17 b010_1 (7037/20800) (25006104066794833/25000000000000000) ⟨(10439664163947537/31250000000000000),(545549553844644369/500000000000000000),(6621634190395739/50000000000000000),(2924085672579979561/1000000000000000000),(8658307910548359/1000000000000000000)⟩ ⟨(7037/20800),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_1_check rfl (b010_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  LocalHeight.absolute pe context job10 s10_18 b010_1 (7037/20800) (25006104066794833/25000000000000000) ⟨(10439664163947537/31250000000000000),(545549553844644369/500000000000000000),(70129529650326459/500000000000000000),(2924085672579979561/1000000000000000000),(9169988010137541/1000000000000000000)⟩ ⟨(7037/20800),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_1_check rfl (b010_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  LocalHeight.absolute pe context job10 s10_19 b010_1 (7037/20800) (25006104066794833/25000000000000000) ⟨(10439664163947537/31250000000000000),(545549553844644369/500000000000000000),(31465337941612837/200000000000000000),(2924085672579979561/1000000000000000000),(5142925759986407/500000000000000000)⟩ ⟨(7037/20800),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_1_check rfl (b010_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0262135835, Lean charge ≤ 0.0262135835. -/
def b010_2 : PairBlock :=
  ⟨.square (439/1300) (166880232323722619/500000000000000000) (68766039935556511/62500000000000000) (25006104066794833/25000000000000000),
   ⟨(231/800), (29/100), (200000000000000003/200000000000000000), (21/50), (95697/500000), (332424647344544817/250000000000000000), (191784218485061/1000000000000000000), 4, 141762511470, (10209816917051381/62500000000000000), 20, [((14571/50000), (9204263749706193/1000000000000000000)), ((7419/25000), (547249389706459/20000000000000000)), ((302099/1000000), (4519351638894749/100000000000000000))]⟩,
   (231/800), 700, (6553395870454307/250000000000000000)⟩

theorem b010_2_check : b010_2.check r 265 = true := by decide +kernel

def b010_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (782869433858419813003/5000000000000000000000), (21/50), (1000000000000000014996722449991/1000000000000000000000000000000), (332999170951941079735241014149/250000000000000000000000000000), (276349352973421586328617/1000000000000000000000000000000)⟩
theorem b010_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((166880232323722619/500000000000000000):ℚ):ℝ)*ℓ + (((68766039935556511/62500000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((439/1300):ℚ)*ℓ)) (Real.exp (((231/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (439/1300) (231/800) (3354/25) b010_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (439/1300) (231/800) (3354/25) b010_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((166880232323722619/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (439/1300) (231/800) (3354/25) b010_2_w := by decide +kernel
  have ed : ((68766039935556511/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (439/1300) (231/800) (3354/25) b010_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  LocalHeight.absolute pe context job10 s10_20 b010_2 (439/1300) (25006104066794833/25000000000000000) ⟨(166880232323722619/500000000000000000),(68766039935556511/62500000000000000),(62521507801405491/500000000000000000),(2926159159258822833/1000000000000000000),(4093341947835377/500000000000000000)⟩ ⟨(439/1300),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  LocalHeight.absolute pe context job10 s10_21 b010_2 (439/1300) (25006104066794833/25000000000000000) ⟨(166880232323722619/500000000000000000),(68766039935556511/62500000000000000),(6621634190395739/50000000000000000),(2926159159258822833/1000000000000000000),(8670492426658497/1000000000000000000)⟩ ⟨(439/1300),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  LocalHeight.absolute pe context job10 s10_22 b010_2 (439/1300) (25006104066794833/25000000000000000) ⟨(166880232323722619/500000000000000000),(68766039935556511/62500000000000000),(70129529650326459/500000000000000000),(2926159159258822833/1000000000000000000),(4591446297352299/500000000000000000)⟩ ⟨(439/1300),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  LocalHeight.absolute pe context job10 s10_23 b010_2 (439/1300) (25006104066794833/25000000000000000) ⟨(166880232323722619/500000000000000000),(68766039935556511/62500000000000000),(31465337941612837/200000000000000000),(2926159159258822833/1000000000000000000),(206006528358749/20000000000000000)⟩ ⟨(439/1300),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0249440174, Lean charge ≤ 0.0249440174. -/
def b010_3 : PairBlock :=
  ⟨.square (7011/20800) (166719389535912911/500000000000000000) (277347874764120637/250000000000000000) (25006104066794833/25000000000000000),
   ⟨(29/100), (233/800), (1000000000000000013/1000000000000000000), (21/50), (2971/15625), (332391569210380107/250000000000000000), (202810263206631/1000000000000000000), 4, 119875439924, (163357070798722169/1000000000000000000), 20, [((292357/1000000), (8094735257366321/1000000000000000000)), ((18567/62500), (12046805342298323/500000000000000000)), ((301787/1000000), (1245017110670347/31250000000000000))]⟩,
   (29/100), 700, (3118002169558207/125000000000000000)⟩

theorem b010_3_check : b010_3.check r 265 = true := by decide +kernel

def b010_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (752008567595878228803/5000000000000000000000), (21/50), (1000000000000000012681340662397/1000000000000000000000000000000), (332999147453182435019942816751/250000000000000000000000000000), (284182272521660019061083/1000000000000000000000000000000)⟩
theorem b010_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((166719389535912911/500000000000000000):ℚ):ℝ)*ℓ + (((277347874764120637/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7011/20800):ℚ)*ℓ)) (Real.exp (((29/100):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (7011/20800) (29/100) (3354/25) b010_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (7011/20800) (29/100) (3354/25) b010_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((166719389535912911/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (7011/20800) (29/100) (3354/25) b010_3_w := by decide +kernel
  have ed : ((277347874764120637/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (7011/20800) (29/100) (3354/25) b010_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  LocalHeight.absolute pe context job10 s10_24 b010_3 (7011/20800) (25006104066794833/25000000000000000) ⟨(166719389535912911/500000000000000000),(277347874764120637/250000000000000000),(62521507801405491/500000000000000000),(117133903584320983/40000000000000000),(8198839790656679/1000000000000000000)⟩ ⟨(7011/20800),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_3_check rfl (b010_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  LocalHeight.absolute pe context job10 s10_25 b010_3 (7011/20800) (25006104066794833/25000000000000000) ⟨(166719389535912911/500000000000000000),(277347874764120637/250000000000000000),(6621634190395739/50000000000000000),(117133903584320983/40000000000000000),(8683366698678509/1000000000000000000)⟩ ⟨(7011/20800),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_3_check rfl (b010_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  LocalHeight.absolute pe context job10 s10_26 b010_3 (7011/20800) (25006104066794833/25000000000000000) ⟨(166719389535912911/500000000000000000),(277347874764120637/250000000000000000),(70129529650326459/500000000000000000),(117133903584320983/40000000000000000),(9196527697692669/1000000000000000000)⟩ ⟨(7011/20800),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_3_check rfl (b010_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  LocalHeight.absolute pe context job10 s10_27 b010_3 (7011/20800) (25006104066794833/25000000000000000) ⟨(166719389535912911/500000000000000000),(277347874764120637/250000000000000000),(31465337941612837/200000000000000000),(117133903584320983/40000000000000000),(5157810364267063/500000000000000000)⟩ ⟨(7011/20800),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_3_check rfl (b010_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0237120344, Lean charge ≤ 0.0237120344. -/
def b010_4 : PairBlock :=
  ⟨.square (3499/10400) (166552141880575533/500000000000000000) (559251972668673303/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(233/800), (117/400), (1000000000000000011/1000000000000000000), (21/50), (94447/500000), (83089147337616519/62500000000000000), (53617554127827/250000000000000000), 4, 101367568533, (81678535473804651/500000000000000000), 20, [((58659/200000), (3498461783219249/500000000000000000)), ((59477/200000), (20845590752429287/1000000000000000000)), ((150737/500000), (6900354415923317/200000000000000000))]⟩,
   (233/800), 700, (23712034440124153/1000000000000000000)⟩

theorem b010_4_check : b010_4.check r 265 = true := by decide +kernel

def b010_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1442446813404616814953/10000000000000000000000), (21/50), (500000000000000005361718253173/500000000000000000000000000000), (83249780822092181606506397343/62500000000000000000000000000), (73059302606131164534219/250000000000000000000000000000)⟩
theorem b010_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((166552141880575533/500000000000000000):ℚ):ℝ)*ℓ + (((559251972668673303/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((3499/10400):ℚ)*ℓ)) (Real.exp (((233/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (3499/10400) (233/800) (3354/25) b010_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (3499/10400) (233/800) (3354/25) b010_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((166552141880575533/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (3499/10400) (233/800) (3354/25) b010_4_w := by decide +kernel
  have ed : ((559251972668673303/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (3499/10400) (233/800) (3354/25) b010_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  LocalHeight.absolute pe context job10 s10_28 b010_4 (3499/10400) (25006104066794833/25000000000000000) ⟨(166552141880575533/500000000000000000),(559251972668673303/500000000000000000),(62521507801405491/500000000000000000),(2930650707698995037/1000000000000000000),(328465877092201/40000000000000000)⟩ ⟨(3499/10400),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  LocalHeight.absolute pe context job10 s10_29 b010_4 (3499/10400) (25006104066794833/25000000000000000) ⟨(166552141880575533/500000000000000000),(559251972668673303/500000000000000000),(6621634190395739/50000000000000000),(2930650707698995037/1000000000000000000),(8696930698795259/1000000000000000000)⟩ ⟨(3499/10400),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  LocalHeight.absolute pe context job10 s10_30 b010_4 (3499/10400) (25006104066794833/25000000000000000) ⟨(166552141880575533/500000000000000000),(559251972668673303/500000000000000000),(70129529650326459/500000000000000000),(2930650707698995037/1000000000000000000),(1842178657928989/200000000000000000)⟩ ⟨(3499/10400),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  LocalHeight.absolute pe context job10 s10_31 b010_4 (3499/10400) (25006104066794833/25000000000000000) ⟨(166552141880575533/500000000000000000),(559251972668673303/500000000000000000),(31465337941612837/200000000000000000),(2930650707698995037/1000000000000000000),(10331734418721537/1000000000000000000)⟩ ⟨(3499/10400),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0225146808, Lean charge ≤ 0.0225146808. -/
def b010_5 : PairBlock :=
  ⟨.square (1397/4160) (332757064850285577/1000000000000000000) (1127594232233071579/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(117/400), (47/160), (100000000000000001/100000000000000000), (21/50), (46911/250000), (66463919686184097/50000000000000000), (45360104605301/200000000000000000), 4, 85717174068, (81678535561840257/500000000000000000), 20, [((36779/125000), (5903905124976597/1000000000000000000)), ((297697/1000000), (17611524040059141/1000000000000000000)), ((150581/500000), (29183659276139221/1000000000000000000))]⟩,
   (117/400), 700, (22514680762149679/1000000000000000000)⟩

theorem b010_5_check : b010_5.check r 265 = true := by decide +kernel

def b010_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1381026183118787179783/10000000000000000000000), (21/50), (1000000000000000009067818109059/1000000000000000000000000000000), (83249774609655278025942008919/62500000000000000000000000000), (75130114907324685997027/250000000000000000000000000000)⟩
theorem b010_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332757064850285577/1000000000000000000):ℚ):ℝ)*ℓ + (((1127594232233071579/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1397/4160):ℚ)*ℓ)) (Real.exp (((117/400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1397/4160) (117/400) (3354/25) b010_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1397/4160) (117/400) (3354/25) b010_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332757064850285577/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1397/4160) (117/400) (3354/25) b010_5_w := by decide +kernel
  have ed : ((1127594232233071579/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1397/4160) (117/400) (3354/25) b010_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  LocalHeight.absolute pe context job10 s10_32 b010_5 (1397/4160) (25006104066794833/25000000000000000) ⟨(332757064850285577/1000000000000000000),(1127594232233071579/1000000000000000000),(62521507801405491/500000000000000000),(586613658071690627/200000000000000000),(8225105533877859/1000000000000000000)⟩ ⟨(1397/4160),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  LocalHeight.absolute pe context job10 s10_33 b010_5 (1397/4160) (25006104066794833/25000000000000000) ⟨(332757064850285577/1000000000000000000),(1127594232233071579/1000000000000000000),(6621634190395739/50000000000000000),(586613658071690627/200000000000000000),(272224520898763/31250000000000000)⟩ ⟨(1397/4160),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  LocalHeight.absolute pe context job10 s10_34 b010_5 (1397/4160) (25006104066794833/25000000000000000) ⟨(332757064850285577/1000000000000000000),(1127594232233071579/1000000000000000000),(70129529650326459/500000000000000000),(586613658071690627/200000000000000000),(1153248703324987/125000000000000000)⟩ ⟨(1397/4160),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  LocalHeight.absolute pe context job10 s10_35 b010_5 (1397/4160) (25006104066794833/25000000000000000) ⟨(332757064850285577/1000000000000000000),(1127594232233071579/1000000000000000000),(31465337941612837/200000000000000000),(586613658071690627/200000000000000000),(10348667775694571/1000000000000000000)⟩ ⟨(1397/4160),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0213518419, Lean charge ≤ 0.0213518419. -/
def b010_6 : PairBlock :=
  ⟨.square (1743/5200) (41549650923186617/125000000000000000) (1136662611254283389/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(47/160), (59/200), (125000000000000001/125000000000000000), (21/50), (93197/500000), (16614024041602263/12500000000000000), (11991986132579/50000000000000000), 4, 72483083460, (163357071331899121/1000000000000000000), 20, [((29517/100000), (2411198043708003/500000000000000000)), ((29801/100000), (3599494382747877/250000000000000000)), ((300849/1000000), (23879412286896327/1000000000000000000))]⟩,
   (47/160), 700, (1334490116844161/62500000000000000)⟩

theorem b010_6_check : b010_6.check r 265 = true := by decide +kernel

def b010_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1319753544743147364989/10000000000000000000000), (21/50), (500000000000000003833907405071/500000000000000000000000000000), (332999072884525643289543635889/250000000000000000000000000000), (309038491452236818788037/1000000000000000000000000000000)⟩
theorem b010_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41549650923186617/125000000000000000):ℚ):ℝ)*ℓ + (((1136662611254283389/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1743/5200):ℚ)*ℓ)) (Real.exp (((47/160):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1743/5200) (47/160) (3354/25) b010_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1743/5200) (47/160) (3354/25) b010_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41549650923186617/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1743/5200) (47/160) (3354/25) b010_6_w := by decide +kernel
  have ed : ((1136662611254283389/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1743/5200) (47/160) (3354/25) b010_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  LocalHeight.absolute pe context job10 s10_36 b010_6 (1743/5200) (25006104066794833/25000000000000000) ⟨(41549650923186617/125000000000000000),(1136662611254283389/1000000000000000000),(62521507801405491/500000000000000000),(2935600146794586783/1000000000000000000),(8239216091265481/1000000000000000000)⟩ ⟨(1743/5200),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  LocalHeight.absolute pe context job10 s10_37 b010_6 (1743/5200) (25006104066794833/25000000000000000) ⟨(41549650923186617/125000000000000000),(1136662611254283389/1000000000000000000),(6621634190395739/50000000000000000),(2935600146794586783/1000000000000000000),(4363064558941731/500000000000000000)⟩ ⟨(1743/5200),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  LocalHeight.absolute pe context job10 s10_38 b010_6 (1743/5200) (25006104066794833/25000000000000000) ⟨(41549650923186617/125000000000000000),(1136662611254283389/1000000000000000000),(70129529650326459/500000000000000000),(2935600146794586783/1000000000000000000),(924181724796567/100000000000000000)⟩ ⟨(1743/5200),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  LocalHeight.absolute pe context job10 s10_39 b010_6 (1743/5200) (25006104066794833/25000000000000000) ⟨(41549650923186617/125000000000000000),(1136662611254283389/1000000000000000000),(31465337941612837/200000000000000000),(2935600146794586783/1000000000000000000),(10366421404500053/1000000000000000000)⟩ ⟨(1743/5200),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0202239902, Lean charge ≤ 0.0202239902. -/
def b010_7 : PairBlock :=
  ⟨.square (6959/20800) (41503099417804927/125000000000000000) (1145709331053079513/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(59/200), (237/800), (1000000000000000007/1000000000000000000), (21/50), (23143/125000), (66447822857388567/50000000000000000), (50725714203811/200000000000000000), 4, 61292237466, (40839267894533663/250000000000000000), 20, [((296107/1000000), (117047473444661/31250000000000000)), ((149161/500000), (5599041859258703/500000000000000000)), ((300537/1000000), (18595518175599011/1000000000000000000))]⟩,
   (59/200), 700, (101119951136191/5000000000000000)⟩

theorem b010_7_check : b010_7.check r 265 = true := by decide +kernel

def b010_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (251725443595547911363/2000000000000000000000), (21/50), (1000000000000000006483961550121/1000000000000000000000000000000), (166499523303059048546990949837/125000000000000000000000000000), (158898980317151003016721/500000000000000000000000000000)⟩
theorem b010_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41503099417804927/125000000000000000):ℚ):ℝ)*ℓ + (((1145709331053079513/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((6959/20800):ℚ)*ℓ)) (Real.exp (((59/200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (6959/20800) (59/200) (3354/25) b010_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (6959/20800) (59/200) (3354/25) b010_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41503099417804927/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (6959/20800) (59/200) (3354/25) b010_7_w := by decide +kernel
  have ed : ((1145709331053079513/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (6959/20800) (59/200) (3354/25) b010_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  LocalHeight.absolute pe context job10 s10_40 b010_7 (6959/20800) (25006104066794833/25000000000000000) ⟨(41503099417804927/125000000000000000),(1145709331053079513/1000000000000000000),(62521507801405491/500000000000000000),(1469123059123796397/500000000000000000),(8253979331325341/1000000000000000000)⟩ ⟨(6959/20800),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  LocalHeight.absolute pe context job10 s10_41 b010_7 (6959/20800) (25006104066794833/25000000000000000) ⟨(41503099417804927/125000000000000000),(1145709331053079513/1000000000000000000),(6621634190395739/50000000000000000),(1469123059123796397/500000000000000000),(8741764821272431/1000000000000000000)⟩ ⟨(6959/20800),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  LocalHeight.absolute pe context job10 s10_42 b010_7 (6959/20800) (25006104066794833/25000000000000000) ⟨(41503099417804927/125000000000000000),(1145709331053079513/1000000000000000000),(70129529650326459/500000000000000000),(1469123059123796397/500000000000000000),(9258376974656867/1000000000000000000)⟩ ⟨(6959/20800),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  LocalHeight.absolute pe context job10 s10_43 b010_7 (6959/20800) (25006104066794833/25000000000000000) ⟨(41503099417804927/125000000000000000),(1145709331053079513/1000000000000000000),(31465337941612837/200000000000000000),(1469123059123796397/500000000000000000),(2076999245189357/200000000000000000)⟩ ⟨(6959/20800),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0191289926, Lean charge ≤ 0.0191289926. -/
def b010_8 : PairBlock :=
  ⟨.square (3473/10400) (66327982328713771/200000000000000000) (1154734637473250233/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(237/800), (119/400), (500000000000000003/500000000000000000), (21/50), (91947/500000), (83048842374838953/62500000000000000), (67052541720349/250000000000000000), 4, 51829174398, (81678535934664153/500000000000000000), 20, [((59409/200000), (1339975013806727/500000000000000000)), ((59727/200000), (8018399450529463/1000000000000000000)), ((4691/15625), (13325170256652927/1000000000000000000))]⟩,
   (237/800), 700, (4782248160017531/250000000000000000)⟩

theorem b010_8_check : b010_8.check r 265 = true := by decide +kernel

def b010_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (598822770737129761397/5000000000000000000000), (21/50), (1000000000000000005482886379551/1000000000000000000000000000000), (83249754895717094846141764329/62500000000000000000000000000), (81701427635051286078557/250000000000000000000000000000)⟩
theorem b010_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((66327982328713771/200000000000000000):ℚ):ℝ)*ℓ + (((1154734637473250233/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((3473/10400):ℚ)*ℓ)) (Real.exp (((237/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (3473/10400) (237/800) (3354/25) b010_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (3473/10400) (237/800) (3354/25) b010_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((66327982328713771/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (3473/10400) (237/800) (3354/25) b010_8_w := by decide +kernel
  have ed : ((1154734637473250233/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (3473/10400) (237/800) (3354/25) b010_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  LocalHeight.absolute pe context job10 s10_44 b010_8 (3473/10400) (25006104066794833/25000000000000000) ⟨(66327982328713771/200000000000000000),(1154734637473250233/1000000000000000000),(62521507801405491/500000000000000000),(588201215533538599/200000000000000000),(4134698117735499/500000000000000000)⟩ ⟨(3473/10400),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  LocalHeight.absolute pe context job10 s10_45 b010_8 (3473/10400) (25006104066794833/25000000000000000) ⟨(66327982328713771/200000000000000000),(1154734637473250233/1000000000000000000),(6621634190395739/50000000000000000),(588201215533538599/200000000000000000),(8758092818339489/1000000000000000000)⟩ ⟨(3473/10400),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  LocalHeight.absolute pe context job10 s10_46 b010_8 (3473/10400) (25006104066794833/25000000000000000) ⟨(66327982328713771/200000000000000000),(1154734637473250233/1000000000000000000),(70129529650326459/500000000000000000),(588201215533538599/200000000000000000),(2318917476877951/250000000000000000)⟩ ⟨(3473/10400),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  LocalHeight.absolute pe context job10 s10_47 b010_8 (3473/10400) (25006104066794833/25000000000000000) ⟨(66327982328713771/200000000000000000),(1154734637473250233/1000000000000000000),(31465337941612837/200000000000000000),(588201215533538599/200000000000000000),(10404393474830219/1000000000000000000)⟩ ⟨(3473/10400),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0180679325, Lean charge ≤ 0.0180679325. -/
def b010_9 : PairBlock :=
  ⟨.square (6933/20800) (13249705527015611/40000000000000000) (36366836675021129/31250000000000000) (25006104066794833/25000000000000000),
   ⟨(119/400), (239/800), (200000000000000001/200000000000000000), (21/50), (45661/250000), (166074554869767759/125000000000000000), (141815043410747/500000000000000000), 4, 43827137495, (163357072213688617/1000000000000000000), 20, [((148991/500000), (404714252710429/250000000000000000)), ((298947/1000000), (2426037583973789/500000000000000000)), ((37489/125000), (403743665327349/50000000000000000))]⟩,
   (119/400), 700, (9033966271829721/500000000000000000)⟩

theorem b010_9_check : b010_9.check r 265 = true := by decide +kernel

def b010_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (568403436247668389603/5000000000000000000000), (21/50), (1000000000000000004636369728397/1000000000000000000000000000000), (83249747948416121395371537567/62500000000000000000000000000), (84017194626201542820811/250000000000000000000000000000)⟩
theorem b010_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((13249705527015611/40000000000000000):ℚ):ℝ)*ℓ + (((36366836675021129/31250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((6933/20800):ℚ)*ℓ)) (Real.exp (((119/400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (6933/20800) (119/400) (3354/25) b010_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (6933/20800) (119/400) (3354/25) b010_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((13249705527015611/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (6933/20800) (119/400) (3354/25) b010_9_w := by decide +kernel
  have ed : ((36366836675021129/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (6933/20800) (119/400) (3354/25) b010_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  LocalHeight.absolute pe context job10 s10_48 b010_9 (6933/20800) (25006104066794833/25000000000000000) ⟨(13249705527015611/40000000000000000),(36366836675021129/31250000000000000),(62521507801405491/500000000000000000),(2943879929415304937/1000000000000000000),(8285468033480263/1000000000000000000)⟩ ⟨(6933/20800),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  LocalHeight.absolute pe context job10 s10_49 b010_9 (6933/20800) (25006104066794833/25000000000000000) ⟨(13249705527015611/40000000000000000),(36366836675021129/31250000000000000),(6621634190395739/50000000000000000),(2943879929415304937/1000000000000000000),(2193778602884659/250000000000000000)⟩ ⟨(6933/20800),0,(779367815744924763/1000000000000000000),(1000000),(6)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  LocalHeight.absolute pe context job10 s10_50 b010_9 (6933/20800) (25006104066794833/25000000000000000) ⟨(13249705527015611/40000000000000000),(36366836675021129/31250000000000000),(70129529650326459/500000000000000000),(2943879929415304937/1000000000000000000),(1858739485191123/200000000000000000)⟩ ⟨(6933/20800),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  LocalHeight.absolute pe context job10 s10_51 b010_9 (6933/20800) (25006104066794833/25000000000000000) ⟨(13249705527015611/40000000000000000),(36366836675021129/31250000000000000),(31465337941612837/200000000000000000),(2943879929415304937/1000000000000000000),(1042461469843287/100000000000000000)⟩ ⟨(6933/20800),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0173742266, Lean charge ≤ 0.0173742266. -/
def b010_10 : PairBlock :=
  ⟨.square (40073448833333333333333402789/120311360000000000000000208000) (331179844637091893/1000000000000000000) (1170993175809659213/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(239/800), (299222270727/1000000000000), (250000000000000001/250000000000000000), (21/50), (181783/1000000), (41514463526330319/31250000000000000), (36845491223227/125000000000000000), 4, 39046039233, (163357072486798563/1000000000000000000), 20, [((59797/200000), (39315083123477/50000000000000000)), ((149727/500000), (1176856599106011/500000000000000000)), ((299923/1000000), (3918671799288809/1000000000000000000))]⟩,
   (239/800), 700, (2171778328226007/125000000000000000)⟩

theorem b010_10_check : b010_10.check r 265 = true := by decide +kernel

def b010_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (217558235557139865271/2000000000000000000000), (21/50), (15625000000000000061258576831/15625000000000000000000000000), (332998981090619894486260455159/250000000000000000000000000000), (339636460035171246514947/1000000000000000000000000000000)⟩
theorem b010_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((331179844637091893/1000000000000000000):ℚ):ℝ)*ℓ + (((1170993175809659213/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((40073448833333333333333402789/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((239/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (40073448833333333333333402789/120311360000000000000000208000) (239/800) (3354/25) b010_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (40073448833333333333333402789/120311360000000000000000208000) (239/800) (3354/25) b010_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((331179844637091893/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (40073448833333333333333402789/120311360000000000000000208000) (239/800) (3354/25) b010_10_w := by decide +kernel
  have ed : ((1170993175809659213/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (40073448833333333333333402789/120311360000000000000000208000) (239/800) (3354/25) b010_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  LocalHeight.absolute pe context job10 s10_52 b010_10 (40073448833333333333333402789/120311360000000000000000208000) (25006104066794833/25000000000000000) ⟨(331179844637091893/1000000000000000000),(1170993175809659213/1000000000000000000),(154934119462728197/1000000000000000000),(147198394429280633/50000000000000000),(1283325940608381/125000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(842982213767816211/1000000000000000000),(1000000),(6)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_53 := job10.block.steps[53]'(by decide +kernel)
theorem s10_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_53 :=
  LocalHeight.absolute pe context job10 s10_53 b010_10 (40073448833333333333333402789/120311360000000000000000208000) (25006104066794833/25000000000000000) ⟨(331179844637091893/1000000000000000000),(1170993175809659213/1000000000000000000),(31465337941612837/200000000000000000),(147198394429280633/50000000000000000),(10425149618562869/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job10.block.steps, PrimeHeightJob r job10 s := by
  intro s hs
  change s∈[s10_0,s10_1,s10_2,s10_3,s10_4,s10_5,s10_6,s10_7,s10_8,s10_9,s10_10,s10_11,s10_12,s10_13,s10_14,s10_15,s10_16,s10_17,s10_18,s10_19,s10_20,s10_21,s10_22,s10_23,s10_24,s10_25,s10_26,s10_27,s10_28,s10_29,s10_30,s10_31,s10_32,s10_33,s10_34,s10_35,s10_36,s10_37,s10_38,s10_39,s10_40,s10_41,s10_42,s10_43,s10_44,s10_45,s10_46,s10_47,s10_48,s10_49,s10_50,s10_51,s10_52,s10_53] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact s10_53_paid pe
#print axioms paid10
def s11_0 := job11.block.steps[0]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.016681148, Lean charge ≤ 0.016681148. -/
def b011_11 : PairBlock :=
  ⟨.square (20747/62400) (165349997034254701/500000000000000000) (587993414606871053/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(149611135363/500000000000), (300416666667/1000000000000), (250000000000000001/250000000000000000), (21/50), (180949/1000000), (166041052242237273/125000000000000000), (152982585920909/500000000000000000), 4, 34912746894, (163357072783189593/1000000000000000000), 20, [((299279/1000000), (47392776711573/250000000000000000)), ((4678/15625), (567073946776523/1000000000000000000)), ((18719/62500), (941095484090629/1000000000000000000))]⟩,
   (1384609166666666666666669047/4627360000000000000000008000), 700, (8340573984352087/500000000000000000)⟩

theorem b011_11_check : b011_11.check r 265 = true := by decide +kernel

def b011_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (263512459857182066393/2500000000000000000000), (21/50), (1000000000000000003679849421573/1000000000000000000000000000000), (33299895351229588925618225217/25000000000000000000000000000), (34882923470358127258261/100000000000000000000000000000)⟩
theorem b011_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((165349997034254701/500000000000000000):ℚ):ℝ)*ℓ + (((587993414606871053/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20747/62400):ℚ)*ℓ)) (Real.exp (((1384609166666666666666669047/4627360000000000000000008000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20747/62400) (1384609166666666666666669047/4627360000000000000000008000) (3354/25) b011_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20747/62400) (1384609166666666666666669047/4627360000000000000000008000) (3354/25) b011_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((165349997034254701/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20747/62400) (1384609166666666666666669047/4627360000000000000000008000) (3354/25) b011_11_w := by decide +kernel
  have ed : ((587993414606871053/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20747/62400) (1384609166666666666666669047/4627360000000000000000008000) (3354/25) b011_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_0 :=
  LocalHeight.absolute pe context job11 s11_0 b011_11 (20747/62400) (25006104066794833/25000000000000000) ⟨(165349997034254701/500000000000000000),(587993414606871053/500000000000000000),(118065686667828193/1000000000000000000),(1473908839669389773/500000000000000000),(7843960607812163/1000000000000000000)⟩ ⟨(20747/62400),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  LocalHeight.absolute pe context job11 s11_1 b011_11 (20747/62400) (25006104066794833/25000000000000000) ⟨(165349997034254701/500000000000000000),(587993414606871053/500000000000000000),(62521507801405491/500000000000000000),(1473908839669389773/500000000000000000),(4153757608804721/500000000000000000)⟩ ⟨(20747/62400),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  LocalHeight.absolute pe context job11 s11_2 b011_11 (20747/62400) (25006104066794833/25000000000000000) ⟨(165349997034254701/500000000000000000),(587993414606871053/500000000000000000),(70129529650326459/500000000000000000),(1473908839669389773/500000000000000000),(1164803431773567/125000000000000000)⟩ ⟨(20747/62400),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  LocalHeight.absolute pe context job11 s11_3 b011_11 (20747/62400) (25006104066794833/25000000000000000) ⟨(165349997034254701/500000000000000000),(587993414606871053/500000000000000000),(31465337941612837/200000000000000000),(1473908839669389773/500000000000000000),(2613088509152367/250000000000000000)⟩ ⟨(20747/62400),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0157188112, Lean charge ≤ 0.0157188112. -/
def b011_12 : PairBlock :=
  ⟨.square (5177/15600) (330267936692434687/1000000000000000000) (1184667440933147813/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(150208333333/500000000000), (301666666667/1000000000000), (250000000000000001/250000000000000000), (21/50), (179727/1000000), (166015273785153843/125000000000000000), (161575404948719/500000000000000000), 4, 29633589046, (81678536640994721/500000000000000000), 20, [((150208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (721/2400), 700, (3929702789020423/250000000000000000)⟩

theorem b011_12_check : b011_12.check r 265 = true := by decide +kernel

def b011_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (124424628394300833099/1250000000000000000000), (21/50), (1000000000000000003135007836909/1000000000000000000000000000000), (166499461925185059564692278353/125000000000000000000000000000), (179358271646811769240549/500000000000000000000000000000)⟩
theorem b011_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((330267936692434687/1000000000000000000):ℚ):ℝ)*ℓ + (((1184667440933147813/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5177/15600):ℚ)*ℓ)) (Real.exp (((721/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (5177/15600) (721/2400) (3354/25) b011_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (5177/15600) (721/2400) (3354/25) b011_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((330267936692434687/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (5177/15600) (721/2400) (3354/25) b011_12_w := by decide +kernel
  have ed : ((1184667440933147813/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (5177/15600) (721/2400) (3354/25) b011_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  LocalHeight.absolute pe context job11 s11_4 b011_12 (5177/15600) (25006104066794833/25000000000000000) ⟨(330267936692434687/1000000000000000000),(1184667440933147813/1000000000000000000),(118065686667828193/1000000000000000000),(1475514096784228761/500000000000000000),(3930482474543767/500000000000000000)⟩ ⟨(5177/15600),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  LocalHeight.absolute pe context job11 s11_5 b011_12 (5177/15600) (25006104066794833/25000000000000000) ⟨(330267936692434687/1000000000000000000),(1184667440933147813/1000000000000000000),(62521507801405491/500000000000000000),(1475514096784228761/500000000000000000),(4162762232296193/500000000000000000)⟩ ⟨(5177/15600),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  LocalHeight.absolute pe context job11 s11_6 b011_12 (5177/15600) (25006104066794833/25000000000000000) ⟨(330267936692434687/1000000000000000000),(1184667440933147813/1000000000000000000),(70129529650326459/500000000000000000),(1475514096784228761/500000000000000000),(4669314091470333/500000000000000000)⟩ ⟨(5177/15600),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  LocalHeight.absolute pe context job11 s11_7 b011_12 (5177/15600) (25006104066794833/25000000000000000) ⟨(330267936692434687/1000000000000000000),(1184667440933147813/1000000000000000000),(31465337941612837/200000000000000000),(1475514096784228761/500000000000000000),(2618753230205163/250000000000000000)⟩ ⟨(5177/15600),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0147635885, Lean charge ≤ 0.0147635885. -/
def b011_13 : PairBlock :=
  ⟨.square (20669/62400) (329829942432329949/1000000000000000000) (37300085331468343/31250000000000000) (25006104066794833/25000000000000000),
   ⟨(150833333333/500000000000), (302916666667/1000000000000), (1000000000000000003/1000000000000000000), (21/50), (178477/1000000), (331974811879802709/250000000000000000), (341729373399097/1000000000000000000), 4, 25058384523, (163357073884275943/1000000000000000000), 20, [((150833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (181/600), 700, (14763588475241227/1000000000000000000)⟩

theorem b011_13_check : b011_13.check r 265 = true := by decide +kernel

def b011_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (467511709023224023211/5000000000000000000000), (21/50), (1000000000000000002650986073237/1000000000000000000000000000000), (266399114678159069756321997/200000000000000000000000000), (295107280310081226001/800000000000000000000000000)⟩
theorem b011_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329829942432329949/1000000000000000000):ℚ):ℝ)*ℓ + (((37300085331468343/31250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20669/62400):ℚ)*ℓ)) (Real.exp (((181/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20669/62400) (181/600) (3354/25) b011_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20669/62400) (181/600) (3354/25) b011_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329829942432329949/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20669/62400) (181/600) (3354/25) b011_13_w := by decide +kernel
  have ed : ((37300085331468343/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20669/62400) (181/600) (3354/25) b011_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  LocalHeight.absolute pe context job11 s11_8 b011_13 (20669/62400) (25006104066794833/25000000000000000) ⟨(329829942432329949/1000000000000000000),(37300085331468343/31250000000000000),(118065686667828193/1000000000000000000),(2954281393616610803/1000000000000000000),(3939106250619633/500000000000000000)⟩ ⟨(20669/62400),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  LocalHeight.absolute pe context job11 s11_9 b011_13 (20669/62400) (25006104066794833/25000000000000000) ⟨(329829942432329949/1000000000000000000),(37300085331468343/31250000000000000),(62521507801405491/500000000000000000),(2954281393616610803/1000000000000000000),(4171895647743507/500000000000000000)⟩ ⟨(20669/62400),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  LocalHeight.absolute pe context job11 s11_10 b011_13 (20669/62400) (25006104066794833/25000000000000000) ⟨(329829942432329949/1000000000000000000),(37300085331468343/31250000000000000),(70129529650326459/500000000000000000),(2954281393616610803/1000000000000000000),(2339779460020629/250000000000000000)⟩ ⟨(20669/62400),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  LocalHeight.absolute pe context job11 s11_11 b011_13 (20669/62400) (25006104066794833/25000000000000000) ⟨(329829942432329949/1000000000000000000),(37300085331468343/31250000000000000),(31465337941612837/200000000000000000),(2954281393616610803/1000000000000000000),(2624498973024653/250000000000000000)⟩ ⟨(20669/62400),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0138413479, Lean charge ≤ 0.0138413479. -/
def b011_14 : PairBlock :=
  ⟨.square (2063/6240) (329379901675788321/1000000000000000000) (1202517872658100853/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(151458333333/500000000000), (304166666667/1000000000000), (1000000000000000003/1000000000000000000), (21/50), (177227/1000000), (41489483979615273/31250000000000000), (45172006794909/125000000000000000), 4, 21189557361, (163357074596528989/1000000000000000000), 20, [((151458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (727/2400), 700, (13841347949438663/1000000000000000000)⟩

theorem b011_14_check : b011_14.check r 265 = true := by decide +kernel

def b011_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (874785905102960957019/10000000000000000000000), (21/50), (200000000000000000448338729987/200000000000000000000000000000), (66599772396090345818855186457/50000000000000000000000000000), (75867969884727048271181/200000000000000000000000000000)⟩
theorem b011_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329379901675788321/1000000000000000000):ℚ):ℝ)*ℓ + (((1202517872658100853/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2063/6240):ℚ)*ℓ)) (Real.exp (((727/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2063/6240) (727/2400) (3354/25) b011_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2063/6240) (727/2400) (3354/25) b011_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329379901675788321/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2063/6240) (727/2400) (3354/25) b011_14_w := by decide +kernel
  have ed : ((1202517872658100853/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2063/6240) (727/2400) (3354/25) b011_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_14 (2063/6240) (25006104066794833/25000000000000000) ⟨(329379901675788321/1000000000000000000),(1202517872658100853/1000000000000000000),(118065686667828193/1000000000000000000),(739412107074681141/250000000000000000),(1579217225677437/200000000000000000)⟩ ⟨(2063/6240),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_14 (2063/6240) (25006104066794833/25000000000000000) ⟨(329379901675788321/1000000000000000000),(1202517872658100853/1000000000000000000),(62521507801405491/500000000000000000),(739412107074681141/250000000000000000),(4181360600268723/500000000000000000)⟩ ⟨(2063/6240),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_14 (2063/6240) (25006104066794833/25000000000000000) ⟨(329379901675788321/1000000000000000000),(1202517872658100853/1000000000000000000),(70129529650326459/500000000000000000),(739412107074681141/250000000000000000),(4690175629268177/500000000000000000)⟩ ⟨(2063/6240),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_14 (2063/6240) (25006104066794833/25000000000000000) ⟨(329379901675788321/1000000000000000000),(1202517872658100853/1000000000000000000),(31465337941612837/200000000000000000),(739412107074681141/250000000000000000),(2104362626076059/200000000000000000)⟩ ⟨(2063/6240),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0129501425, Lean charge ≤ 0.0129501425. -/
def b011_15 : PairBlock :=
  ⟨.square (20591/62400) (328917891059486397/1000000000000000000) (605706548131245171/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(152083333333/500000000000), (305416666667/1000000000000), (500000000000000001/500000000000000000), (21/50), (175977/1000000), (165926771608633011/125000000000000000), (191076130455663/500000000000000000), 4, 17918048179, (81678537719413233/500000000000000000), 20, [((152083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73/240), 700, (12950142478425049/1000000000000000000)⟩

theorem b011_15_check : b011_15.check r 265 = true := by decide +kernel

def b011_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (203670734860569388087/2500000000000000000000), (21/50), (1000000000000000001895592915743/1000000000000000000000000000000), (332998829724123027698805024117/250000000000000000000000000000), (390091958990767064991961/1000000000000000000000000000000)⟩
theorem b011_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328917891059486397/1000000000000000000):ℚ):ℝ)*ℓ + (((605706548131245171/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20591/62400):ℚ)*ℓ)) (Real.exp (((73/240):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20591/62400) (73/240) (3354/25) b011_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20591/62400) (73/240) (3354/25) b011_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328917891059486397/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20591/62400) (73/240) (3354/25) b011_15_w := by decide +kernel
  have ed : ((605706548131245171/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20591/62400) (73/240) (3354/25) b011_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_15 (20591/62400) (25006104066794833/25000000000000000) ⟨(328917891059486397/1000000000000000000),(605706548131245171/500000000000000000),(118065686667828193/1000000000000000000),(2961129365426625361/1000000000000000000),(1582917646458191/200000000000000000)⟩ ⟨(20591/62400),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_15 (20591/62400) (25006104066794833/25000000000000000) ⟨(328917891059486397/1000000000000000000),(605706548131245171/500000000000000000),(62521507801405491/500000000000000000),(2961129365426625361/1000000000000000000),(8382316723440159/1000000000000000000)⟩ ⟨(20591/62400),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_15 (20591/62400) (25006104066794833/25000000000000000) ⟨(328917891059486397/1000000000000000000),(605706548131245171/500000000000000000),(70129529650326459/500000000000000000),(2961129365426625361/1000000000000000000),(9402331291532113/1000000000000000000)⟩ ⟨(20591/62400),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_15 (20591/62400) (25006104066794833/25000000000000000) ⟨(328917891059486397/1000000000000000000),(605706548131245171/500000000000000000),(31465337941612837/200000000000000000),(2961129365426625361/1000000000000000000),(10546467836095127/1000000000000000000)⟩ ⟨(20591/62400),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0120864846, Lean charge ≤ 0.0120864846. -/
def b011_16 : PairBlock :=
  ⟨.square (2569/7800) (13137759451393373/40000000000000000) (610144314065347219/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(152708333333/500000000000), (306666666667/1000000000000), (500000000000000001/500000000000000000), (21/50), (174727/1000000), (331787631205017963/250000000000000000), (404122931660679/1000000000000000000), 4, 15151635547, (163357076434912121/1000000000000000000), 20, [((152708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (733/2400), 700, (12086484580910197/1000000000000000000)⟩

theorem b011_16_check : b011_16.check r 265 = true := by decide +kernel

def b011_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (188678247203987541957/2500000000000000000000), (21/50), (31250000000000000050091485827/31250000000000000000000000000), (332998796553512367901697378601/250000000000000000000000000000), (401148829210699434207133/1000000000000000000000000000000)⟩
theorem b011_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((13137759451393373/40000000000000000):ℚ):ℝ)*ℓ + (((610144314065347219/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2569/7800):ℚ)*ℓ)) (Real.exp (((733/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2569/7800) (733/2400) (3354/25) b011_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2569/7800) (733/2400) (3354/25) b011_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((13137759451393373/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2569/7800) (733/2400) (3354/25) b011_16_w := by decide +kernel
  have ed : ((610144314065347219/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2569/7800) (733/2400) (3354/25) b011_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_16 (2569/7800) (25006104066794833/25000000000000000) ⟨(13137759451393373/40000000000000000),(610144314065347219/500000000000000000),(118065686667828193/1000000000000000000),(7411810757177069/2500000000000000),(317348857881379/40000000000000000)⟩ ⟨(2569/7800),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_16 (2569/7800) (25006104066794833/25000000000000000) ⟨(13137759451393373/40000000000000000),(610144314065347219/500000000000000000),(62521507801405491/500000000000000000),(7411810757177069/2500000000000000),(8402580653945531/1000000000000000000)⟩ ⟨(2569/7800),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_16 (2569/7800) (25006104066794833/25000000000000000) ⟨(13137759451393373/40000000000000000),(610144314065347219/500000000000000000),(70129529650326459/500000000000000000),(7411810757177069/2500000000000000),(4712530534147529/500000000000000000)⟩ ⟨(2569/7800),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_16 (2569/7800) (25006104066794833/25000000000000000) ⟨(13137759451393373/40000000000000000),(610144314065347219/500000000000000000),(31465337941612837/200000000000000000),(7411810757177069/2500000000000000),(5285981759626381/500000000000000000)⟩ ⟨(2569/7800),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0112582727, Lean charge ≤ 0.0112582727. -/
def b011_17 : PairBlock :=
  ⟨.square (20513/62400) (32795826213274523/100000000000000000) (1229144692550801817/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(153333333333/500000000000), (307916666667/1000000000000), (500000000000000001/500000000000000000), (21/50), (173477/1000000), (165858964892012307/125000000000000000), (213678369329231/500000000000000000), 4, 12812336336, (163357077612864873/1000000000000000000), 20, [((153333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (23/75), 700, (2814568176629317/250000000000000000)⟩

theorem b011_17_check : b011_17.check r 265 = true := by decide +kernel

def b011_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10857414645590407943/156250000000000000000), (21/50), (62500000000000000084715470087/62500000000000000000000000000), (66599752488541019749142190483/50000000000000000000000000000), (82503819660083619269839/200000000000000000000000000000)⟩
theorem b011_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((32795826213274523/100000000000000000):ℚ):ℝ)*ℓ + (((1229144692550801817/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20513/62400):ℚ)*ℓ)) (Real.exp (((23/75):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20513/62400) (23/75) (3354/25) b011_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20513/62400) (23/75) (3354/25) b011_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((32795826213274523/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20513/62400) (23/75) (3354/25) b011_17_w := by decide +kernel
  have ed : ((1229144692550801817/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20513/62400) (23/75) (3354/25) b011_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_17 (20513/62400) (25006104066794833/25000000000000000) ⟨(32795826213274523/100000000000000000),(1229144692550801817/1000000000000000000),(118065686667828193/1000000000000000000),(1484216684213812709/500000000000000000),(1988372159857393/250000000000000000)⟩ ⟨(20513/62400),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_17 (20513/62400) (25006104066794833/25000000000000000) ⟨(32795826213274523/100000000000000000),(1229144692550801817/1000000000000000000),(62521507801405491/500000000000000000),(1484216684213812709/500000000000000000),(8423516028285393/1000000000000000000)⟩ ⟨(20513/62400),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_17 (20513/62400) (25006104066794833/25000000000000000) ⟨(32795826213274523/100000000000000000),(1229144692550801817/1000000000000000000),(70129529650326459/500000000000000000),(1484216684213812709/500000000000000000),(1889708798905073/200000000000000000)⟩ ⟨(20513/62400),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_17 (20513/62400) (25006104066794833/25000000000000000) ⟨(32795826213274523/100000000000000000),(1229144692550801817/1000000000000000000),(31465337941612837/200000000000000000),(1484216684213812709/500000000000000000),(331196999999407/31250000000000000)⟩ ⟨(20513/62400),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0104538312, Lean charge ≤ 0.0104538312. -/
def b011_18 : PairBlock :=
  ⟨.square (10237/31200) (327460792478051191/1000000000000000000) (12379815114303581/10000000000000000) (25006104066794833/25000000000000000),
   ⟨(153958333333/500000000000), (309166666667/1000000000000), (500000000000000001/500000000000000000), (21/50), (172227/1000000), (331644221093866467/250000000000000000), (451926302044511/1000000000000000000), 4, 10834207427, (163357079005890343/1000000000000000000), 20, [((153958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (739/2400), 700, (5226915619293157/500000000000000000)⟩

theorem b011_18_check : b011_18.check r 265 = true := by decide +kernel

def b011_18_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158791521275080710771/2500000000000000000000), (21/50), (500000000000000000573088280659/500000000000000000000000000000), (332998727365052037515578273719/250000000000000000000000000000), (424211649320828140575427/1000000000000000000000000000000)⟩
theorem b011_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327460792478051191/1000000000000000000):ℚ):ℝ)*ℓ + (((12379815114303581/10000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10237/31200):ℚ)*ℓ)) (Real.exp (((739/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10237/31200) (739/2400) (3354/25) b011_18_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10237/31200) (739/2400) (3354/25) b011_18_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327460792478051191/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10237/31200) (739/2400) (3354/25) b011_18_w := by decide +kernel
  have ed : ((12379815114303581/10000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10237/31200) (739/2400) (3354/25) b011_18_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_18 (10237/31200) (25006104066794833/25000000000000000) ⟨(327460792478051191/1000000000000000000),(12379815114303581/10000000000000000),(118065686667828193/1000000000000000000),(2972256719707783497/1000000000000000000),(7973892909622639/1000000000000000000)⟩ ⟨(10237/31200),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_18 (10237/31200) (25006104066794833/25000000000000000) ⟨(327460792478051191/1000000000000000000),(12379815114303581/10000000000000000),(62521507801405491/500000000000000000),(2972256719707783497/1000000000000000000),(4222563064907759/500000000000000000)⟩ ⟨(10237/31200),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_18 (10237/31200) (25006104066794833/25000000000000000) ⟨(327460792478051191/1000000000000000000),(12379815114303581/10000000000000000),(70129529650326459/500000000000000000),(2972256719707783497/1000000000000000000),(4736391876559399/500000000000000000)⟩ ⟨(10237/31200),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_18 (10237/31200) (25006104066794833/25000000000000000) ⟨(327460792478051191/1000000000000000000),(12379815114303581/10000000000000000),(31465337941612837/200000000000000000),(2972256719707783497/1000000000000000000),(5312746704667137/500000000000000000)⟩ ⟨(10237/31200),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00968444854, Lean charge ≤ 0.00968444854. -/
def b011_19 : PairBlock :=
  ⟨.square (4087/12480) (326951650303686641/1000000000000000000) (1246799304337700379/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(154583333333/500000000000), (310416666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (170977/1000000), (165783137374454097/125000000000000000), (238954208515301/500000000000000000), 4, 9161486828, (163357080653256891/1000000000000000000), 20, [((154583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (371/1200), 700, (1210556067479997/125000000000000000)⟩

theorem b011_19_check : b011_19.check r 265 = true := by decide +kernel

def b011_19_w : Q5.RestrictedCheck.SlabWit := ⟨26, (287793074047575944423/5000000000000000000000), (21/50), (62500000000000000060575967023/62500000000000000000000000000), (66599738258629729994905663569/50000000000000000000000000000), (87247123423335031445477/200000000000000000000000000000)⟩
theorem b011_19_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((326951650303686641/1000000000000000000):ℚ):ℝ)*ℓ + (((1246799304337700379/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4087/12480):ℚ)*ℓ)) (Real.exp (((371/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (4087/12480) (371/1200) (3354/25) b011_19_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (4087/12480) (371/1200) (3354/25) b011_19_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((326951650303686641/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (4087/12480) (371/1200) (3354/25) b011_19_w := by decide +kernel
  have ed : ((1246799304337700379/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (4087/12480) (371/1200) (3354/25) b011_19_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_19 (4087/12480) (25006104066794833/25000000000000000) ⟨(326951650303686641/1000000000000000000),(1246799304337700379/1000000000000000000),(118065686667828193/1000000000000000000),(2976194544045519473/1000000000000000000),(7994937591897899/1000000000000000000)⟩ ⟨(4087/12480),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_19 (4087/12480) (25006104066794833/25000000000000000) ⟨(326951650303686641/1000000000000000000),(1246799304337700379/1000000000000000000),(62521507801405491/500000000000000000),(2976194544045519473/1000000000000000000),(8467414489866353/1000000000000000000)⟩ ⟨(4087/12480),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_19 (4087/12480) (25006104066794833/25000000000000000) ⟨(326951650303686641/1000000000000000000),(1246799304337700379/1000000000000000000),(70129529650326459/500000000000000000),(2976194544045519473/1000000000000000000),(9497784305120953/1000000000000000000)⟩ ⟨(4087/12480),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_19 (4087/12480) (25006104066794833/25000000000000000) ⟨(326951650303686641/1000000000000000000),(1246799304337700379/1000000000000000000),(31465337941612837/200000000000000000),(2976194544045519473/1000000000000000000),(2130707238072757/200000000000000000)⟩ ⟨(4087/12480),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00894181279, Lean charge ≤ 0.00894181279. -/
def b011_20 : PairBlock :=
  ⟨.square (5099/15600) (16321545385726673/50000000000000000) (1255598288542232561/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(155208333333/500000000000), (311666666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (169727/1000000), (82870961779549953/62500000000000000), (126346073483349/250000000000000000), 4, 7747021779, (20419635325175321/125000000000000000), 20, [((155208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (149/480), 700, (2235453198578991/250000000000000000)⟩

theorem b011_20_check : b011_20.check r 265 = true := by decide +kernel

def b011_20_w : Q5.RestrictedCheck.SlabWit := ⟨26, (516133257740377729467/10000000000000000000000), (21/50), (12500000000000000010244698151/12500000000000000000000000000), (83249663549703410119973977953/62500000000000000000000000000), (112150098863293342007349/250000000000000000000000000000)⟩
theorem b011_20_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((16321545385726673/50000000000000000):ℚ):ℝ)*ℓ + (((1255598288542232561/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5099/15600):ℚ)*ℓ)) (Real.exp (((149/480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (5099/15600) (149/480) (3354/25) b011_20_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (5099/15600) (149/480) (3354/25) b011_20_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((16321545385726673/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (5099/15600) (149/480) (3354/25) b011_20_w := by decide +kernel
  have ed : ((1255598288542232561/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (5099/15600) (149/480) (3354/25) b011_20_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_20 (5099/15600) (25006104066794833/25000000000000000) ⟨(16321545385726673/50000000000000000),(1255598288542232561/1000000000000000000),(118065686667828193/1000000000000000000),(119209882337142169/40000000000000000),(801662625568227/100000000000000000)⟩ ⟨(5099/15600),0,(367939768123528041/500000000000000000),(1000000),(6)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_20 (5099/15600) (25006104066794833/25000000000000000) ⟨(16321545385726673/50000000000000000),(1255598288542232561/1000000000000000000),(62521507801405491/500000000000000000),(119209882337142169/40000000000000000),(8490384888807269/1000000000000000000)⟩ ⟨(5099/15600),0,(189327894606199057/250000000000000000),(1000000),(6)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_20 (5099/15600) (25006104066794833/25000000000000000) ⟨(16321545385726673/50000000000000000),(1255598288542232561/1000000000000000000),(70129529650326459/500000000000000000),(119209882337142169/40000000000000000),(4761774945460511/500000000000000000)⟩ ⟨(5099/15600),0,(100258303438730109/125000000000000000),(1000000),(6)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_20 (5099/15600) (25006104066794833/25000000000000000) ⟨(16321545385726673/50000000000000000),(1255598288542232561/1000000000000000000),(31465337941612837/200000000000000000),(119209882337142169/40000000000000000),(10682437099456757/1000000000000000000)⟩ ⟨(5099/15600),0,(106183269288659417/125000000000000000),(1000000),(6)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00822508963, Lean charge ≤ 0.00822508963. -/
def b011_21 : PairBlock :=
  ⟨.square (20357/62400) (81474658987767707/250000000000000000) (316094669763569059/250000000000000000) (25006104066794833/25000000000000000),
   ⟨(155833333333/500000000000), (312916666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (168477/1000000), (331396680563978001/250000000000000000), (534439812007333/1000000000000000000), 4, 6550939556, (40839271226311041/250000000000000000), 20, [((155833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (187/600), 700, (8225089627059137/1000000000000000000)⟩

theorem b011_21_check : b011_21.check r 265 = true := by decide +kernel

def b011_21_w : Q5.RestrictedCheck.SlabWit := ⟨26, (456805960710923020337/10000000000000000000000), (21/50), (250000000000000000173259867507/250000000000000000000000000000), (16649930802653346762563729901/12500000000000000000000000000), (23065782217745812090033/50000000000000000000000000000)⟩
theorem b011_21_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((81474658987767707/250000000000000000):ℚ):ℝ)*ℓ + (((316094669763569059/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20357/62400):ℚ)*ℓ)) (Real.exp (((187/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20357/62400) (187/600) (3354/25) b011_21_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20357/62400) (187/600) (3354/25) b011_21_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((81474658987767707/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20357/62400) (187/600) (3354/25) b011_21_w := by decide +kernel
  have ed : ((316094669763569059/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20357/62400) (187/600) (3354/25) b011_21_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_21 (20357/62400) (25006104066794833/25000000000000000) ⟨(81474658987767707/250000000000000000),(316094669763569059/250000000000000000),(23608414470062007/200000000000000000),(1492207254723883057/500000000000000000),(8037354833846149/1000000000000000000)⟩ ⟨(20357/62400),0,(367939768123528041/500000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_21 (20357/62400) (25006104066794833/25000000000000000) ⟨(81474658987767707/250000000000000000),(316094669763569059/250000000000000000),(1953406339840007/15625000000000000),(1492207254723883057/500000000000000000),(212808461598481/25000000000000000)⟩ ⟨(20357/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_21 (20357/62400) (25006104066794833/25000000000000000) ⟨(81474658987767707/250000000000000000),(316094669763569059/250000000000000000),(35057751521690811/250000000000000000),(1492207254723883057/500000000000000000),(1909634983841581/200000000000000000)⟩ ⟨(20357/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_21 (20357/62400) (25006104066794833/25000000000000000) ⟨(81474658987767707/250000000000000000),(316094669763569059/250000000000000000),(157295222797484997/1000000000000000000),(1492207254723883057/500000000000000000),(1071005866061409/100000000000000000)⟩ ⟨(20357/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00754319876, Lean charge ≤ 0.00754319876. -/
def b011_22 : PairBlock :=
  ⟨.square (10159/31200) (325354905402601357/1000000000000000000) (636570344331726479/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(156458333333/500000000000), (314166666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (167227/1000000), (2650436021091099/2000000000000000), (4521326302967/8000000000000000), 4, 5539523482, (81678543814862641/500000000000000000), 20, [((156458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (751/2400), 700, (1508639752783963/200000000000000000)⟩

theorem b011_22_check : b011_22.check r 265 = true := by decide +kernel

def b011_22_w : Q5.RestrictedCheck.SlabWit := ⟨26, (397602818658734683237/10000000000000000000000), (21/50), (200000000000000000117207871803/200000000000000000000000000000), (332998576826107041590567274441/250000000000000000000000000000), (474391297652803144241853/1000000000000000000000000000000)⟩
theorem b011_22_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((325354905402601357/1000000000000000000):ℚ):ℝ)*ℓ + (((636570344331726479/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10159/31200):ℚ)*ℓ)) (Real.exp (((751/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10159/31200) (751/2400) (3354/25) b011_22_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10159/31200) (751/2400) (3354/25) b011_22_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((325354905402601357/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10159/31200) (751/2400) (3354/25) b011_22_w := by decide +kernel
  have ed : ((636570344331726479/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10159/31200) (751/2400) (3354/25) b011_22_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_22 (10159/31200) (25006104066794833/25000000000000000) ⟨(325354905402601357/1000000000000000000),(636570344331726479/500000000000000000),(23608414470062007/200000000000000000),(597739434653682173/200000000000000000),(4030169258909289/500000000000000000)⟩ ⟨(10159/31200),0,(367939768123528041/500000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_22 (10159/31200) (25006104066794833/25000000000000000) ⟨(325354905402601357/1000000000000000000),(636570344331726479/500000000000000000),(1953406339840007/15625000000000000),(597739434653682173/200000000000000000),(1707336082977557/200000000000000000)⟩ ⟨(10159/31200),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_22 (10159/31200) (25006104066794833/25000000000000000) ⟨(325354905402601357/1000000000000000000),(636570344331726479/500000000000000000),(35057751521690811/250000000000000000),(597739434653682173/200000000000000000),(9575478956343657/1000000000000000000)⟩ ⟨(10159/31200),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_22 (10159/31200) (25006104066794833/25000000000000000) ⟨(325354905402601357/1000000000000000000),(636570344331726479/500000000000000000),(157295222797484997/1000000000000000000),(597739434653682173/200000000000000000),(10740685229761583/1000000000000000000)⟩ ⟨(10159/31200),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00688485331, Lean charge ≤ 0.00688485331. -/
def b011_23 : PairBlock :=
  ⟨.square (20279/62400) (324799785620403483/1000000000000000000) (1281884527977171869/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(157083333333/500000000000), (315416666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (165977/1000000), (331207025221904739/250000000000000000), (597658259365087/1000000000000000000), 4, 4684262486, (163357090851647037/1000000000000000000), 20, [((157083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (377/1200), 700, (6884853305883683/1000000000000000000)⟩

theorem b011_23_check : b011_23.check r 265 = true := by decide +kernel

def b011_23_w : Q5.RestrictedCheck.SlabWit := ⟨26, (6770448159045117199/200000000000000000000), (21/50), (1000000000000000000495559264901/1000000000000000000000000000000), (332998536487287765365749253331/250000000000000000000000000000), (487837570744878083582223/1000000000000000000000000000000)⟩
theorem b011_23_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324799785620403483/1000000000000000000):ℚ):ℝ)*ℓ + (((1281884527977171869/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20279/62400):ℚ)*ℓ)) (Real.exp (((377/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20279/62400) (377/1200) (3354/25) b011_23_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20279/62400) (377/1200) (3354/25) b011_23_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324799785620403483/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20279/62400) (377/1200) (3354/25) b011_23_w := by decide +kernel
  have ed : ((1281884527977171869/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20279/62400) (377/1200) (3354/25) b011_23_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_23 (20279/62400) (25006104066794833/25000000000000000) ⟨(324799785620403483/1000000000000000000),(1281884527977171869/1000000000000000000),(23608414470062007/200000000000000000),(598619071123918193/200000000000000000),(4041989092109747/500000000000000000)⟩ ⟨(20279/62400),0,(367939768123528041/500000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_23 (20279/62400) (25006104066794833/25000000000000000) ⟨(324799785620403483/1000000000000000000),(1281884527977171869/1000000000000000000),(1953406339840007/15625000000000000),(598619071123918193/200000000000000000),(8561717114864227/1000000000000000000)⟩ ⟨(20279/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_23 (20279/62400) (25006104066794833/25000000000000000) ⟨(324799785620403483/1000000000000000000),(1281884527977171869/1000000000000000000),(35057751521690811/250000000000000000),(598619071123918193/200000000000000000),(9603562284066997/1000000000000000000)⟩ ⟨(20279/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_23 (20279/62400) (25006104066794833/25000000000000000) ⟨(324799785620403483/1000000000000000000),(1281884527977171869/1000000000000000000),(157295222797484997/1000000000000000000),(598619071123918193/200000000000000000),(5386092959310341/500000000000000000)⟩ ⟨(20279/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00625434764, Lean charge ≤ 0.00625434764. -/
def b011_24 : PairBlock :=
  ⟨.square (253/780) (324233345330500147/1000000000000000000) (1290610405457809731/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(157708333333/500000000000), (316666666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (164727/1000000), (331103943642804603/250000000000000000), (632018785731799/1000000000000000000), 4, 3961047391, (2041963683272913/12500000000000000), 20, [((157708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (757/2400), 700, (3127173819228847/500000000000000000)⟩

theorem b011_24_check : b011_24.check r 265 = true := by decide +kernel

def b011_24_w : Q5.RestrictedCheck.SlabWit := ⟨26, (139781659712355126927/5000000000000000000000), (21/50), (1000000000000000000419048620629/1000000000000000000000000000000), (332998495005094268568799751037/250000000000000000000000000000), (501664968577143733416321/1000000000000000000000000000000)⟩
theorem b011_24_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324233345330500147/1000000000000000000):ℚ):ℝ)*ℓ + (((1290610405457809731/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((253/780):ℚ)*ℓ)) (Real.exp (((757/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (253/780) (757/2400) (3354/25) b011_24_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (253/780) (757/2400) (3354/25) b011_24_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324233345330500147/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (253/780) (757/2400) (3354/25) b011_24_w := by decide +kernel
  have ed : ((1290610405457809731/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (253/780) (757/2400) (3354/25) b011_24_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_24 (253/780) (25006104066794833/25000000000000000) ⟨(324233345330500147/1000000000000000000),(1290610405457809731/1000000000000000000),(23608414470062007/200000000000000000),(1498804695902367233/500000000000000000),(8108278356152459/1000000000000000000)⟩ ⟨(253/780),0,(367939768123528041/500000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_24 (253/780) (25006104066794833/25000000000000000) ⟨(324233345330500147/1000000000000000000),(1290610405457809731/1000000000000000000),(1953406339840007/15625000000000000),(1498804695902367233/500000000000000000),(8587453354274019/1000000000000000000)⟩ ⟨(253/780),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_24 (253/780) (25006104066794833/25000000000000000) ⟨(324233345330500147/1000000000000000000),(1290610405457809731/1000000000000000000),(35057751521690811/250000000000000000),(1498804695902367233/500000000000000000),(9632430275710927/1000000000000000000)⟩ ⟨(253/780),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_24 (253/780) (25006104066794833/25000000000000000) ⟨(324233345330500147/1000000000000000000),(1290610405457809731/1000000000000000000),(157295222797484997/1000000000000000000),(1498804695902367233/500000000000000000),(337642711074573/31250000000000000)⟩ ⟨(253/780),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00565556318, Lean charge ≤ 0.00565556318. -/
def b011_25 : PairBlock :=
  ⟨.square (20201/62400) (64731130489243007/200000000000000000) (649659263729674347/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(158333333333/500000000000), (317916666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (163477/1000000), (165497467852425621/125000000000000000), (334177382524793/500000000000000000), 4, 3349491298, (5104909348990301/31250000000000000), 20, [((158333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19/60), 700, (565556317859221/100000000000000000)⟩

theorem b011_25_check : b011_25.check r 265 = true := by decide +kernel

def b011_25_w : Q5.RestrictedCheck.SlabWit := ⟨26, (220724158126027475063/10000000000000000000000), (21/50), (500000000000000000177175323809/500000000000000000000000000000), (41624806543389806030336068707/31250000000000000000000000000), (64485536731323221310431/125000000000000000000000000000)⟩
theorem b011_25_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64731130489243007/200000000000000000):ℚ):ℝ)*ℓ + (((649659263729674347/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20201/62400):ℚ)*ℓ)) (Real.exp (((19/60):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20201/62400) (19/60) (3354/25) b011_25_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20201/62400) (19/60) (3354/25) b011_25_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((64731130489243007/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20201/62400) (19/60) (3354/25) b011_25_w := by decide +kernel
  have ed : ((649659263729674347/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20201/62400) (19/60) (3354/25) b011_25_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_25 (20201/62400) (25006104066794833/25000000000000000) ⟨(64731130489243007/200000000000000000),(649659263729674347/500000000000000000),(23608414470062007/200000000000000000),(3002239646731455891/1000000000000000000),(8133243799820253/1000000000000000000)⟩ ⟨(20201/62400),0,(367939768123528041/500000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_25 (20201/62400) (25006104066794833/25000000000000000) ⟨(64731130489243007/200000000000000000),(649659263729674347/500000000000000000),(1953406339840007/15625000000000000),(3002239646731455891/1000000000000000000),(861389418098827/100000000000000000)⟩ ⟨(20201/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_25 (20201/62400) (25006104066794833/25000000000000000) ⟨(64731130489243007/200000000000000000),(649659263729674347/500000000000000000),(35057751521690811/250000000000000000),(3002239646731455891/1000000000000000000),(1932417718680839/200000000000000000)⟩ ⟨(20201/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_25 (20201/62400) (25006104066794833/25000000000000000) ⟨(64731130489243007/200000000000000000),(649659263729674347/500000000000000000),(157295222797484997/1000000000000000000),(3002239646731455891/1000000000000000000),(10837834088191777/1000000000000000000)⟩ ⟨(20201/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00508029728, Lean charge ≤ 0.00508029728. -/
def b011_26 : PairBlock :=
  ⟨.square (10081/31200) (12922670963219333/40000000000000000) (163501137282914119/125000000000000000) (25006104066794833/25000000000000000),
   ⟨(158958333333/500000000000), (319166666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (162227/1000000), (4135995758628009/3125000000000000), (8834747123997/12500000000000000), 4, 2832354892, (163357104496233607/1000000000000000000), 20, [((158958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (763/2400), 700, (5080297277773853/1000000000000000000)⟩

theorem b011_26_check : b011_26.check r 265 = true := by decide +kernel

def b011_26_w : Q5.RestrictedCheck.SlabWit := ⟨26, (81001771539741116293/5000000000000000000000), (21/50), (250000000000000000074910389443/250000000000000000000000000000), (332998408480033617542121866991/250000000000000000000000000000), (530506655460819292711003/1000000000000000000000000000000)⟩
theorem b011_26_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12922670963219333/40000000000000000):ℚ):ℝ)*ℓ + (((163501137282914119/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10081/31200):ℚ)*ℓ)) (Real.exp (((763/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10081/31200) (763/2400) (3354/25) b011_26_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10081/31200) (763/2400) (3354/25) b011_26_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((12922670963219333/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10081/31200) (763/2400) (3354/25) b011_26_w := by decide +kernel
  have ed : ((163501137282914119/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10081/31200) (763/2400) (3354/25) b011_26_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_26 (10081/31200) (25006104066794833/25000000000000000) ⟨(12922670963219333/40000000000000000),(163501137282914119/125000000000000000),(23608414470062007/200000000000000000),(601397302992213551/200000000000000000),(8158879526728137/1000000000000000000)⟩ ⟨(10081/31200),0,(367939768123528041/500000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_26 (10081/31200) (25006104066794833/25000000000000000) ⟨(12922670963219333/40000000000000000),(163501137282914119/125000000000000000),(1953406339840007/15625000000000000),(601397302992213551/200000000000000000),(864104490267721/100000000000000000)⟩ ⟨(10081/31200),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_26 (10081/31200) (25006104066794833/25000000000000000) ⟨(12922670963219333/40000000000000000),(163501137282914119/125000000000000000),(35057751521690811/250000000000000000),(601397302992213551/200000000000000000),(2423135797672177/250000000000000000)⟩ ⟨(10081/31200),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_26 (10081/31200) (25006104066794833/25000000000000000) ⟨(12922670963219333/40000000000000000),(163501137282914119/125000000000000000),(157295222797484997/1000000000000000000),(601397302992213551/200000000000000000),(2717998649511109/250000000000000000)⟩ ⟨(10081/31200),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00453145345, Lean charge ≤ 0.00453145345. -/
def b011_27 : PairBlock :=
  ⟨.square (20123/62400) (80616694139480529/250000000000000000) (658341160057009283/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(159583333333/500000000000), (320416666667/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (160977/1000000), (165378879146322609/125000000000000000), (373706951225797/500000000000000000), 4, 2395060479, (163357110797672723/1000000000000000000), 20, [((159583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (383/1200), 700, (906290690850799/200000000000000000)⟩

theorem b011_27_check : b011_27.check r 265 = true := by decide +kernel

def b011_27_w : Q5.RestrictedCheck.SlabWit := ⟨26, (103400107042950614443/10000000000000000000000), (21/50), (200000000000000000050675828447/200000000000000000000000000000), (41624795421196058643442640913/31250000000000000000000000000), (68192934647118852453029/125000000000000000000000000000)⟩
theorem b011_27_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80616694139480529/250000000000000000):ℚ):ℝ)*ℓ + (((658341160057009283/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20123/62400):ℚ)*ℓ)) (Real.exp (((383/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20123/62400) (383/1200) (3354/25) b011_27_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20123/62400) (383/1200) (3354/25) b011_27_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((80616694139480529/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20123/62400) (383/1200) (3354/25) b011_27_w := by decide +kernel
  have ed : ((658341160057009283/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20123/62400) (383/1200) (3354/25) b011_27_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_27 (20123/62400) (25006104066794833/25000000000000000) ⟨(80616694139480529/250000000000000000),(658341160057009283/500000000000000000),(23608414470062007/200000000000000000),(3011850420777685311/1000000000000000000),(818519079609109/100000000000000000)⟩ ⟨(20123/62400),0,(367939768123528041/500000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_27 (20123/62400) (25006104066794833/25000000000000000) ⟨(80616694139480529/250000000000000000),(658341160057009283/500000000000000000),(1953406339840007/15625000000000000),(3011850420777685311/1000000000000000000),(541806943084981/62500000000000000)⟩ ⟨(20123/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_27 (20123/62400) (25006104066794833/25000000000000000) ⟨(80616694139480529/250000000000000000),(658341160057009283/500000000000000000),(35057751521690811/250000000000000000),(3011850420777685311/1000000000000000000),(2430950078844819/250000000000000000)⟩ ⟨(20123/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_27 (20123/62400) (25006104066794833/25000000000000000) ⟨(80616694139480529/250000000000000000),(658341160057009283/500000000000000000),(157295222797484997/1000000000000000000),(3011850420777685311/1000000000000000000),(10907055292033679/1000000000000000000)⟩ ⟨(20123/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0042179789, Lean charge ≤ 0.0042179789. -/
def b011_28 : PairBlock :=
  ⟨.square (25841947833333333333333378151/80207573333333333333333472000) (322183477871194789/1000000000000000000) (165478072590448073/125000000000000000) (25006104066794833/25000000000000000),
   ⟨(160208333333/500000000000), (321007862433/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (20007/125000), (165331739293533273/125000000000000000), (389420235488909/500000000000000000), 4, 2116676400, (4083927904139009/25000000000000000), 20, [((160208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (769/2400), 700, (2108989450046657/500000000000000000)⟩

theorem b011_28_check : b011_28.check r 265 = true := by decide +kernel

def b011_28_w : Q5.RestrictedCheck.SlabWit := ⟨26, (55141624464094679069/10000000000000000000000), (21/50), (500000000000000000107129648833/500000000000000000000000000000), (332998341591096866473065603783/250000000000000000000000000000), (552802967711175644798739/1000000000000000000000000000000)⟩
theorem b011_28_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((322183477871194789/1000000000000000000):ℚ):ℝ)*ℓ + (((165478072590448073/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((25841947833333333333333378151/80207573333333333333333472000):ℚ)*ℓ)) (Real.exp (((769/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (3354/25) b011_28_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (3354/25) b011_28_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((322183477871194789/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (3354/25) b011_28_w := by decide +kernel
  have ed : ((165478072590448073/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (3354/25) b011_28_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_28 (25841947833333333333333378151/80207573333333333333333472000) (25006104066794833/25000000000000000) ⟨(322183477871194789/1000000000000000000),(165478072590448073/125000000000000000),(70771782748996671/500000000000000000),(3013951588593726893/1000000000000000000),(4914210004331169/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(805811347682431499/1000000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_28 (25841947833333333333333378151/80207573333333333333333472000) (25006104066794833/25000000000000000) ⟨(322183477871194789/1000000000000000000),(165478072590448073/125000000000000000),(149908366846994357/1000000000000000000),(3013951588593726893/1000000000000000000),(10409250233319727/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(829280111169059289/1000000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_70 := job11.block.steps[70]'(by decide +kernel)
theorem s11_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_70 :=
  LocalHeight.absolute pe context job11 s11_70 b011_28 (25841947833333333333333378151/80207573333333333333333472000) (25006104066794833/25000000000000000) ⟨(322183477871194789/1000000000000000000),(165478072590448073/125000000000000000),(157295222797484997/1000000000000000000),(3013951588593726893/1000000000000000000),(546108722629189/50000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job11.block.steps, PrimeHeightJob r job11 s := by
  intro s hs
  change s∈[s11_0,s11_1,s11_2,s11_3,s11_4,s11_5,s11_6,s11_7,s11_8,s11_9,s11_10,s11_11,s11_12,s11_13,s11_14,s11_15,s11_16,s11_17,s11_18,s11_19,s11_20,s11_21,s11_22,s11_23,s11_24,s11_25,s11_26,s11_27,s11_28,s11_29,s11_30,s11_31,s11_32,s11_33,s11_34,s11_35,s11_36,s11_37,s11_38,s11_39,s11_40,s11_41,s11_42,s11_43,s11_44,s11_45,s11_46,s11_47,s11_48,s11_49,s11_50,s11_51,s11_52,s11_53,s11_54,s11_55,s11_56,s11_57,s11_58,s11_59,s11_60,s11_61,s11_62,s11_63,s11_64,s11_65,s11_66,s11_67,s11_68,s11_69,s11_70] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact s11_70_paid pe
#print axioms paid11
def s12_0 := job12.block.steps[0]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.0038317896, Lean charge ≤ 0.0038317896. -/
def b012_29 : PairBlock :=
  ⟨.square (20071/62400) (1256445291142793/3906250000000000) (166128108592630859/125000000000000000) (25006104066794833/25000000000000000),
   ⟨(10031495701/31250000000), (161041666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (159223/1000000), (165287398772320929/125000000000000000), (404200409226357/500000000000000000), 4, 1892865546, (81678560813058333/500000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (12873630833333333333333355449/40103786666666666666666736000), 700, (3831789597211763/1000000000000000000)⟩

theorem b012_29_check : b012_29.check r 265 = true := by decide +kernel

def b012_29_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10001871967473778263/5000000000000000000000), (21/50), (250000000000000000049480456219/250000000000000000000000000000), (166499150613538895975362966047/125000000000000000000000000000), (283128820368008212344651/500000000000000000000000000000)⟩
theorem b012_29_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((1256445291142793/3906250000000000):ℚ):ℝ)*ℓ + (((166128108592630859/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20071/62400):ℚ)*ℓ)) (Real.exp (((12873630833333333333333355449/40103786666666666666666736000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (3354/25) b012_29_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (3354/25) b012_29_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((1256445291142793/3906250000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (3354/25) b012_29_w := by decide +kernel
  have ed : ((166128108592630859/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (3354/25) b012_29_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s12_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_0 :=
  LocalHeight.absolute pe context job12 s12_0 b012_29 (20071/62400) (25006104066794833/25000000000000000) ⟨(1256445291142793/3906250000000000),(166128108592630859/125000000000000000),(1953406339840007/15625000000000000),(3018461630991125947/1000000000000000000),(4353426531353751/500000000000000000)⟩ ⟨(20071/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_29_check rfl (b012_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_1 := job12.block.steps[1]'(by decide +kernel)
theorem s12_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_1 :=
  LocalHeight.absolute pe context job12 s12_1 b012_29 (20071/62400) (25006104066794833/25000000000000000) ⟨(1256445291142793/3906250000000000),(166128108592630859/125000000000000000),(35057751521690811/250000000000000000),(3018461630991125947/1000000000000000000),(76299682138201/7812500000000000)⟩ ⟨(20071/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_29_check rfl (b012_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_2 := job12.block.steps[2]'(by decide +kernel)
theorem s12_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_2 :=
  LocalHeight.absolute pe context job12 s12_2 b012_29 (20071/62400) (25006104066794833/25000000000000000) ⟨(1256445291142793/3906250000000000),(166128108592630859/125000000000000000),(74259119550283013/500000000000000000),(3018461630991125947/1000000000000000000),(5171760968452203/500000000000000000)⟩ ⟨(20071/62400),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_29_check rfl (b012_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_3 := job12.block.steps[3]'(by decide +kernel)
theorem s12_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_3 :=
  LocalHeight.absolute pe context job12 s12_3 b012_29 (20071/62400) (25006104066794833/25000000000000000) ⟨(1256445291142793/3906250000000000),(166128108592630859/125000000000000000),(157295222797484997/1000000000000000000),(3018461630991125947/1000000000000000000),(2738698286198997/250000000000000000)⟩ ⟨(20071/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_29_check rfl (b012_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_4 := job12.block.steps[4]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00344668425, Lean charge ≤ 0.00344668425. -/
def b012_30 : PairBlock :=
  ⟨.square (313/975) (12841025641025641/40000000000000000) (133199301230642537/100000000000000000) (25006104066794833/25000000000000000),
   ⟨(322083333333/1000000000000), (161666666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (158589/1000000), (165252526498556223/125000000000000000), (415824500481259/500000000000000000), 4, 1738520393, (81678563105474317/500000000000000000), 20, [((322083333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (313/975), 700, (689336849522963/200000000000000000)⟩

theorem b012_30_check : b012_30.check r 265 = true := by decide +kernel

theorem b012_30_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12841025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((133199301230642537/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((313/975):ℚ)*ℓ)) (Real.exp (((313/975):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (313/975) (3354/25) (83249563269151585660609168659/62500000000000000000000000000) (145576949471446463610447/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (313/975) (3354/25) (83249563269151585660609168659/62500000000000000000000000000) (145576949471446463610447/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_4 :=
  LocalHeight.absolute pe context job12 s12_4 b012_30 (313/975) (25006104066794833/25000000000000000) ⟨(12841025641025641/40000000000000000),(133199301230642537/100000000000000000),(1953406339840007/15625000000000000),(3023963947915267191/1000000000000000000),(8738569221861601/1000000000000000000)⟩ ⟨(313/975),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_5 := job12.block.steps[5]'(by decide +kernel)
theorem s12_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_5 :=
  LocalHeight.absolute pe context job12 s12_5 b012_30 (313/975) (25006104066794833/25000000000000000) ⟨(12841025641025641/40000000000000000),(133199301230642537/100000000000000000),(35057751521690811/250000000000000000),(3023963947915267191/1000000000000000000),(9801934900427927/1000000000000000000)⟩ ⟨(313/975),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_6 := job12.block.steps[6]'(by decide +kernel)
theorem s12_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_6 :=
  LocalHeight.absolute pe context job12 s12_6 b012_30 (313/975) (25006104066794833/25000000000000000) ⟨(12841025641025641/40000000000000000),(133199301230642537/100000000000000000),(74259119550283013/500000000000000000),(3023963947915267191/1000000000000000000),(10381199934408451/1000000000000000000)⟩ ⟨(313/975),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_7 := job12.block.steps[7]'(by decide +kernel)
theorem s12_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_7 :=
  LocalHeight.absolute pe context job12 s12_7 b012_30 (313/975) (25006104066794833/25000000000000000) ⟨(12841025641025641/40000000000000000),(133199301230642537/100000000000000000),(157295222797484997/1000000000000000000),(3023963947915267191/1000000000000000000),(2748674449813401/250000000000000000)⟩ ⟨(313/975),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_8 := job12.block.steps[8]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00311471921, Lean charge ≤ 0.00311471921. -/
def b012_31 : PairBlock :=
  ⟨.square (19993/62400) (12816025641025641/40000000000000000) (266398562849076101/200000000000000000) (25006104066794833/25000000000000000),
   ⟨(323333333333/1000000000000), (162291666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (158277/1000000), (330469997912974767/250000000000000000), (843334029008411/1000000000000000000), 4, 1667251534, (163357128614474927/1000000000000000000), 20, [((323333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19993/62400), 700, (3114719213999321/1000000000000000000)⟩

theorem b012_31_check : b012_31.check r 265 = true := by decide +kernel

theorem b012_31_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12816025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((266398562849076101/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19993/62400):ℚ)*ℓ)) (Real.exp (((19993/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19993/62400) (3354/25) (83249550890336281568169791637/62500000000000000000000000000) (149703221239477276736121/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19993/62400) (3354/25) (83249550890336281568169791637/62500000000000000000000000000) (149703221239477276736121/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_8 :=
  LocalHeight.absolute pe context job12 s12_8 b012_31 (19993/62400) (25006104066794833/25000000000000000) ⟨(12816025641025641/40000000000000000),(266398562849076101/200000000000000000),(1953406339840007/15625000000000000),(302969000692986067/100000000000000000),(2192917063354421/250000000000000000)⟩ ⟨(19993/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_9 := job12.block.steps[9]'(by decide +kernel)
theorem s12_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_9 :=
  LocalHeight.absolute pe context job12 s12_9 b012_31 (19993/62400) (25006104066794833/25000000000000000) ⟨(12816025641025641/40000000000000000),(266398562849076101/200000000000000000),(35057751521690811/250000000000000000),(302969000692986067/100000000000000000),(9839061636435039/1000000000000000000)⟩ ⟨(19993/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_10 := job12.block.steps[10]'(by decide +kernel)
theorem s12_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_10 :=
  LocalHeight.absolute pe context job12 s12_10 b012_31 (19993/62400) (25006104066794833/25000000000000000) ⟨(12816025641025641/40000000000000000),(266398562849076101/200000000000000000),(74259119550283013/500000000000000000),(302969000692986067/100000000000000000),(2605130187365887/250000000000000000)⟩ ⟨(19993/62400),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_11 := job12.block.steps[11]'(by decide +kernel)
theorem s12_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_11 :=
  LocalHeight.absolute pe context job12 s12_11 b012_31 (19993/62400) (25006104066794833/25000000000000000) ⟨(12816025641025641/40000000000000000),(266398562849076101/200000000000000000),(157295222797484997/1000000000000000000),(302969000692986067/100000000000000000),(5518171178432849/500000000000000000)⟩ ⟨(19993/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_12 := job12.block.steps[12]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.0027867498, Lean charge ≤ 0.0027867498. -/
def b012_32 : PairBlock :=
  ⟨.square (9977/31200) (12791025641025641/40000000000000000) (266398522114088143/200000000000000000) (25006104066794833/25000000000000000),
   ⟨(324583333333/1000000000000), (162916666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (39491/250000), (5163036493059369/3906250000000000), (13362835646877/15625000000000000), 4, 1598689774, (40839282782236471/250000000000000000), 20, [((324583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9977/31200), 700, (557349959983691/200000000000000000)⟩

theorem b012_32_check : b012_32.check r 265 = true := by decide +kernel

theorem b012_32_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12791025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((266398522114088143/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9977/31200):ℚ)*ℓ)) (Real.exp (((9977/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9977/31200) (3354/25) (332998152642610178755314542637/250000000000000000000000000000) (615785796607081561819121/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9977/31200) (3354/25) (332998152642610178755314542637/250000000000000000000000000000) (615785796607081561819121/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_12 :=
  LocalHeight.absolute pe context job12 s12_12 b012_32 (9977/31200) (25006104066794833/25000000000000000) ⟨(12791025641025641/40000000000000000),(266398522114088143/200000000000000000),(1953406339840007/15625000000000000),(1517718896369852153/500000000000000000),(1760991139501577/200000000000000000)⟩ ⟨(9977/31200),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_13 := job12.block.steps[13]'(by decide +kernel)
theorem s12_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_13 :=
  LocalHeight.absolute pe context job12 s12_13 b012_32 (9977/31200) (25006104066794833/25000000000000000) ⟨(12791025641025641/40000000000000000),(266398522114088143/200000000000000000),(35057751521690811/250000000000000000),(1517718896369852153/500000000000000000),(39505598848933/4000000000000000)⟩ ⟨(9977/31200),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_14 := job12.block.steps[14]'(by decide +kernel)
theorem s12_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_14 :=
  LocalHeight.absolute pe context job12 s12_14 b012_32 (9977/31200) (25006104066794833/25000000000000000) ⟨(12791025641025641/40000000000000000),(266398522114088143/200000000000000000),(74259119550283013/500000000000000000),(1517718896369852153/500000000000000000),(10460065393859259/1000000000000000000)⟩ ⟨(9977/31200),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_15 := job12.block.steps[15]'(by decide +kernel)
theorem s12_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_15 :=
  LocalHeight.absolute pe context job12 s12_15 b012_32 (9977/31200) (25006104066794833/25000000000000000) ⟨(12791025641025641/40000000000000000),(266398522114088143/200000000000000000),(157295222797484997/1000000000000000000),(1517718896369852153/500000000000000000),(5539111985731469/500000000000000000)⟩ ⟨(9977/31200),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_16 := job12.block.steps[16]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00246426907, Lean charge ≤ 0.00246426907. -/
def b012_33 : PairBlock :=
  ⟨.square (3983/12480) (12766025641025641/40000000000000000) (1331992401122484269/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(325833333333/1000000000000), (163541666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (39413/250000), (82599571715258799/62500000000000000), (216809428247067/250000000000000000), 4, 1533153128, (163357133742698449/1000000000000000000), 20, [((325833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (3983/12480), 700, (2464269073742689/1000000000000000000)⟩

theorem b012_33_check : b012_33.check r 265 = true := by decide +kernel

theorem b012_33_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12766025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331992401122484269/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((3983/12480):ℚ)*ℓ)) (Real.exp (((3983/12480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (3983/12480) (3354/25) (332998100280621067439203125009/250000000000000000000000000000) (633239792977520265624997/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (3983/12480) (3354/25) (332998100280621067439203125009/250000000000000000000000000000) (633239792977520265624997/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_16 :=
  LocalHeight.absolute pe context job12 s12_16 b012_33 (3983/12480) (25006104066794833/25000000000000000) ⟨(12766025641025641/40000000000000000),(1331992401122484269/1000000000000000000),(1953406339840007/15625000000000000),(1520603714624914191/500000000000000000),(8838432986941339/1000000000000000000)⟩ ⟨(3983/12480),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_17 := job12.block.steps[17]'(by decide +kernel)
theorem s12_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_17 :=
  LocalHeight.absolute pe context job12 s12_17 b012_33 (3983/12480) (25006104066794833/25000000000000000) ⟨(12766025641025641/40000000000000000),(1331992401122484269/1000000000000000000),(35057751521690811/250000000000000000),(1520603714624914191/500000000000000000),(9913950734985187/1000000000000000000)⟩ ⟨(3983/12480),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_18 := job12.block.steps[18]'(by decide +kernel)
theorem s12_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_18 :=
  LocalHeight.absolute pe context job12 s12_18 b012_33 (3983/12480) (25006104066794833/25000000000000000) ⟨(12766025641025641/40000000000000000),(1331992401122484269/1000000000000000000),(74259119550283013/500000000000000000),(1520603714624914191/500000000000000000),(10499835569736713/1000000000000000000)⟩ ⟨(3983/12480),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_19 := job12.block.steps[19]'(by decide +kernel)
theorem s12_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_19 :=
  LocalHeight.absolute pe context job12 s12_19 b012_33 (3983/12480) (25006104066794833/25000000000000000) ⟨(12766025641025641/40000000000000000),(1331992401122484269/1000000000000000000),(157295222797484997/1000000000000000000),(1520603714624914191/500000000000000000),(695021527861119/62500000000000000)⟩ ⟨(3983/12480),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_20 := job12.block.steps[20]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00217521061, Lean charge ≤ 0.00217521061. -/
def b012_34 : PairBlock :=
  ⟨.square (4969/15600) (12741025641025641/40000000000000000) (5327968742951517/4000000000000000) (25006104066794833/25000000000000000),
   ⟨(327083333333/1000000000000), (164166666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (157339/1000000), (330361613680524843/250000000000000000), (879462106491719/1000000000000000000), 4, 1470105847, (20419642059637441/125000000000000000), 20, [((327083333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (4969/15600), 700, (2175210614568967/1000000000000000000)⟩

theorem b012_34_check : b012_34.check r 265 = true := by decide +kernel

theorem b012_34_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12741025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((5327968742951517/4000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4969/15600):ℚ)*ℓ)) (Real.exp (((4969/15600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4969/15600) (3354/25) (33299804643446981251162218381/25000000000000000000000000000) (65118851006249612593873/100000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4969/15600) (3354/25) (33299804643446981251162218381/25000000000000000000000000000) (65118851006249612593873/100000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_20 :=
  LocalHeight.absolute pe context job12 s12_20 b012_34 (4969/15600) (25006104066794833/25000000000000000) ⟨(12741025641025641/40000000000000000),(5327968742951517/4000000000000000),(1953406339840007/15625000000000000),(1523499520654756687/500000000000000000),(8872101568175187/1000000000000000000)⟩ ⟨(4969/15600),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_21 := job12.block.steps[21]'(by decide +kernel)
theorem s12_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_21 :=
  LocalHeight.absolute pe context job12 s12_21 b012_34 (4969/15600) (25006104066794833/25000000000000000) ⟨(12741025641025641/40000000000000000),(5327968742951517/4000000000000000),(35057751521690811/250000000000000000),(1523499520654756687/500000000000000000),(497585816358113/50000000000000000)⟩ ⟨(4969/15600),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_22 := job12.block.steps[22]'(by decide +kernel)
theorem s12_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_22 :=
  LocalHeight.absolute pe context job12 s12_22 b012_34 (4969/15600) (25006104066794833/25000000000000000) ⟨(12741025641025641/40000000000000000),(5327968742951517/4000000000000000),(74259119550283013/500000000000000000),(1523499520654756687/500000000000000000),(1053983299545053/100000000000000000)⟩ ⟨(4969/15600),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_23 := job12.block.steps[23]'(by decide +kernel)
theorem s12_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_23 :=
  LocalHeight.absolute pe context job12 s12_23 b012_34 (4969/15600) (25006104066794833/25000000000000000) ⟨(12741025641025641/40000000000000000),(5327968742951517/4000000000000000),(157295222797484997/1000000000000000000),(1523499520654756687/500000000000000000),(11162705599714833/1000000000000000000)⟩ ⟨(4969/15600),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_24 := job12.block.steps[24]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00191922641, Lean charge ≤ 0.00191922641. -/
def b012_35 : PairBlock :=
  ⟨.square (19837/62400) (12716025641025641/40000000000000000) (133199196424835571/100000000000000000) (25006104066794833/25000000000000000),
   ⟨(328333333333/1000000000000), (164791666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (157027/1000000), (165162271605984927/125000000000000000), (445909464671691/500000000000000000), 4, 1409840366, (32671427863893207/200000000000000000), 20, [((328333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19837/62400), 700, (239903301418461/125000000000000000)⟩

theorem b012_35_check : b012_35.check r 265 = true := by decide +kernel

theorem b012_35_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12716025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((133199196424835571/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19837/62400):ℚ)*ℓ)) (Real.exp (((19837/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19837/62400) (3354/25) (332997991062088927501677667383/250000000000000000000000000000) (669645970357499440777539/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19837/62400) (3354/25) (332997991062088927501677667383/250000000000000000000000000000) (669645970357499440777539/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_24 :=
  LocalHeight.absolute pe context job12 s12_24 b012_35 (19837/62400) (25006104066794833/25000000000000000) ⟨(12716025641025641/40000000000000000),(133199196424835571/100000000000000000),(1953406339840007/15625000000000000),(763203188680327659/250000000000000000),(1781192580294189/200000000000000000)⟩ ⟨(19837/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_25 := job12.block.steps[25]'(by decide +kernel)
theorem s12_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_25 :=
  LocalHeight.absolute pe context job12 s12_25 b012_35 (19837/62400) (25006104066794833/25000000000000000) ⟨(12716025641025641/40000000000000000),(133199196424835571/100000000000000000),(35057751521690811/250000000000000000),(763203188680327659/250000000000000000),(499484906336003/50000000000000000)⟩ ⟨(19837/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_26 := job12.block.steps[26]'(by decide +kernel)
theorem s12_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_26 :=
  LocalHeight.absolute pe context job12 s12_26 b012_35 (19837/62400) (25006104066794833/25000000000000000) ⟨(12716025641025641/40000000000000000),(133199196424835571/100000000000000000),(74259119550283013/500000000000000000),(763203188680327659/250000000000000000),(5290029702877287/500000000000000000)⟩ ⟨(19837/62400),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_27 := job12.block.steps[27]'(by decide +kernel)
theorem s12_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_27 :=
  LocalHeight.absolute pe context job12 s12_27 b012_35 (19837/62400) (25006104066794833/25000000000000000) ⟨(12716025641025641/40000000000000000),(133199196424835571/100000000000000000),(157295222797484997/1000000000000000000),(763203188680327659/250000000000000000),(5602654635273177/500000000000000000)⟩ ⟨(19837/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_28 := job12.block.steps[28]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00169141323, Lean charge ≤ 0.00169141323. -/
def b012_36 : PairBlock :=
  ⟨.square (9899/31200) (12691025641025641/40000000000000000) (266398347296174843/200000000000000000) (25006104066794833/25000000000000000),
   ⟨(329583333333/1000000000000), (165416666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (78357/500000), (165143415278539443/125000000000000000), (452194907153519/500000000000000000), 4, 1351864030, (163357142293033593/1000000000000000000), 20, [((329583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9899/31200), 700, (338282645325519/200000000000000000)⟩

theorem b012_36_check : b012_36.check r 265 = true := by decide +kernel

theorem b012_36_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12691025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((266398347296174843/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9899/31200):ℚ)*ℓ)) (Real.exp (((9899/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9899/31200) (3354/25) (332997934120218553915245879603/250000000000000000000000000000) (688626593815361584706799/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9899/31200) (3354/25) (332997934120218553915245879603/250000000000000000000000000000) (688626593815361584706799/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_28 :=
  LocalHeight.absolute pe context job12 s12_28 b012_36 (9899/31200) (25006104066794833/25000000000000000) ⟨(12691025641025641/40000000000000000),(266398347296174843/200000000000000000),(1953406339840007/15625000000000000),(3058648696250166953/1000000000000000000),(2235004615263239/250000000000000000)⟩ ⟨(9899/31200),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_29 := job12.block.steps[29]'(by decide +kernel)
theorem s12_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_29 :=
  LocalHeight.absolute pe context job12 s12_29 b012_36 (9899/31200) (25006104066794833/25000000000000000) ⟨(12691025641025641/40000000000000000),(266398347296174843/200000000000000000),(35057751521690811/250000000000000000),(3058648696250166953/1000000000000000000),(5013948893638047/500000000000000000)⟩ ⟨(9899/31200),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_30 := job12.block.steps[30]'(by decide +kernel)
theorem s12_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_30 :=
  LocalHeight.absolute pe context job12 s12_30 b012_36 (9899/31200) (25006104066794833/25000000000000000) ⟨(12691025641025641/40000000000000000),(266398347296174843/200000000000000000),(74259119550283013/500000000000000000),(3058648696250166953/1000000000000000000),(10620516551990203/1000000000000000000)⟩ ⟨(9899/31200),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_31 := job12.block.steps[31]'(by decide +kernel)
theorem s12_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_31 :=
  LocalHeight.absolute pe context job12 s12_31 b012_36 (9899/31200) (25006104066794833/25000000000000000) ⟨(12691025641025641/40000000000000000),(266398347296174843/200000000000000000),(157295222797484997/1000000000000000000),(3058648696250166953/1000000000000000000),(562407865655643/50000000000000000)⟩ ⟨(9899/31200),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_32 := job12.block.steps[32]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00148815167, Lean charge ≤ 0.00148815167. -/
def b012_37 : PairBlock :=
  ⟨.square (19759/62400) (12666025641025641/40000000000000000) (1331991502257490657/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(330833333333/1000000000000), (166041666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (78201/500000), (20640544334581581/15625000000000000), (57318555139473/62500000000000000), 4, 1296445751, (163357145384009887/1000000000000000000), 20, [((330833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19759/62400), 700, (1488151667116601/1000000000000000000)⟩

theorem b012_37_check : b012_37.check r 265 = true := by decide +kernel

theorem b012_37_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12666025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331991502257490657/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19759/62400):ℚ)*ℓ)) (Real.exp (((19759/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19759/62400) (3354/25) (130077295142333072002057929/97656250000000000000000000) (276619222309332647357/390625000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19759/62400) (3354/25) (130077295142333072002057929/97656250000000000000000000) (276619222309332647357/390625000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_32 :=
  LocalHeight.absolute pe context job12 s12_32 b012_37 (19759/62400) (25006104066794833/25000000000000000) ⟨(12666025641025641/40000000000000000),(1331991502257490657/1000000000000000000),(1953406339840007/15625000000000000),(612901398726530869/200000000000000000),(1794853947053797/200000000000000000)⟩ ⟨(19759/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_33 := job12.block.steps[33]'(by decide +kernel)
theorem s12_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_33 :=
  LocalHeight.absolute pe context job12 s12_33 b012_37 (19759/62400) (25006104066794833/25000000000000000) ⟨(12666025641025641/40000000000000000),(1331991502257490657/1000000000000000000),(35057751521690811/250000000000000000),(612901398726530869/200000000000000000),(5033158489144959/500000000000000000)⟩ ⟨(19759/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_34 := job12.block.steps[34]'(by decide +kernel)
theorem s12_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_34 :=
  LocalHeight.absolute pe context job12 s12_34 b012_37 (19759/62400) (25006104066794833/25000000000000000) ⟨(12666025641025641/40000000000000000),(1331991502257490657/1000000000000000000),(74259119550283013/500000000000000000),(612901398726530869/200000000000000000),(5330603101138519/500000000000000000)⟩ ⟨(19759/62400),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_35 := job12.block.steps[35]'(by decide +kernel)
theorem s12_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_35 :=
  LocalHeight.absolute pe context job12 s12_35 b012_37 (19759/62400) (25006104066794833/25000000000000000) ⟨(12666025641025641/40000000000000000),(1331991502257490657/1000000000000000000),(157295222797484997/1000000000000000000),(612901398726530869/200000000000000000),(2258250320004911/200000000000000000)⟩ ⟨(19759/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_36 := job12.block.steps[36]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00130684992, Lean charge ≤ 0.00130684992. -/
def b012_38 : PairBlock :=
  ⟨.square (493/1560) (12641025641025641/40000000000000000) (133199126139521723/100000000000000000) (25006104066794833/25000000000000000),
   ⟨(332083333333/1000000000000), (166666666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (156089/1000000), (165104963880447723/125000000000000000), (465012039850759/500000000000000000), 4, 1243132499, (163357148617662847/1000000000000000000), 20, [((332083333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (493/1560), 700, (1306849917071479/1000000000000000000)⟩

theorem b012_38_check : b012_38.check r 265 = true := by decide +kernel

theorem b012_38_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12641025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((133199126139521723/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((493/1560):ℚ)*ℓ)) (Real.exp (((493/1560):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (493/1560) (3354/25) (332997815348804307513450344979/250000000000000000000000000000) (728217065230828849885007/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (493/1560) (3354/25) (332997815348804307513450344979/250000000000000000000000000000) (728217065230828849885007/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_36 :=
  LocalHeight.absolute pe context job12 s12_36 b012_38 (493/1560) (25006104066794833/25000000000000000) ⟨(12641025641025641/40000000000000000),(133199126139521723/100000000000000000),(1953406339840007/15625000000000000),(3070387775586306571/1000000000000000000),(9008718226752967/1000000000000000000)⟩ ⟨(493/1560),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_37 := job12.block.steps[37]'(by decide +kernel)
theorem s12_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_37 :=
  LocalHeight.absolute pe context job12 s12_37 b012_38 (493/1560) (25006104066794833/25000000000000000) ⟨(12641025641025641/40000000000000000),(133199126139521723/100000000000000000),(35057751521690811/250000000000000000),(3070387775586306571/1000000000000000000),(2526239346311423/250000000000000000)⟩ ⟨(493/1560),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_38 := job12.block.steps[38]'(by decide +kernel)
theorem s12_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_38 :=
  LocalHeight.absolute pe context job12 s12_38 b012_38 (493/1560) (25006104066794833/25000000000000000) ⟨(12641025641025641/40000000000000000),(133199126139521723/100000000000000000),(74259119550283013/500000000000000000),(3070387775586306571/1000000000000000000),(1337766267713289/125000000000000000)⟩ ⟨(493/1560),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_39 := job12.block.steps[39]'(by decide +kernel)
theorem s12_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_39 :=
  LocalHeight.absolute pe context job12 s12_39 b012_38 (493/1560) (25006104066794833/25000000000000000) ⟨(12641025641025641/40000000000000000),(133199126139521723/100000000000000000),(157295222797484997/1000000000000000000),(3070387775586306571/1000000000000000000),(11334594021866223/1000000000000000000)⟩ ⟨(493/1560),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_40 := job12.block.steps[40]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.0011444447, Lean charge ≤ 0.0011444447. -/
def b012_39 : PairBlock :=
  ⟨.square (19681/62400) (12616025641025641/40000000000000000) (665995506852939737/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(333333333333/1000000000000), (167291666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (155777/1000000), (165085363019792403/125000000000000000), (471545660069199/500000000000000000), 4, 1192171558, (163357151978993751/1000000000000000000), 20, [((333333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19681/62400), 700, (572222348491339/500000000000000000)⟩

theorem b012_39_check : b012_39.check r 265 = true := by decide +kernel

theorem b012_39_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12616025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((665995506852939737/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19681/62400):ℚ)*ℓ)) (Real.exp (((19681/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19681/62400) (3354/25) (332997753426469868511014360379/250000000000000000000000000000) (748857843377162995213207/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19681/62400) (3354/25) (332997753426469868511014360379/250000000000000000000000000000) (748857843377162995213207/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_40 :=
  LocalHeight.absolute pe context job12 s12_40 b012_39 (19681/62400) (25006104066794833/25000000000000000) ⟨(12616025641025641/40000000000000000),(665995506852939737/500000000000000000),(1953406339840007/15625000000000000),(3076291171819063751/1000000000000000000),(4521682726294973/500000000000000000)⟩ ⟨(19681/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_41 := job12.block.steps[41]'(by decide +kernel)
theorem s12_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_41 :=
  LocalHeight.absolute pe context job12 s12_41 b012_39 (19681/62400) (25006104066794833/25000000000000000) ⟨(12616025641025641/40000000000000000),(665995506852939737/500000000000000000),(35057751521690811/250000000000000000),(3076291171819063751/1000000000000000000),(10143820709837191/1000000000000000000)⟩ ⟨(19681/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_42 := job12.block.steps[42]'(by decide +kernel)
theorem s12_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_42 :=
  LocalHeight.absolute pe context job12 s12_42 b012_39 (19681/62400) (25006104066794833/25000000000000000) ⟨(12616025641025641/40000000000000000),(665995506852939737/500000000000000000),(74259119550283013/500000000000000000),(3076291171819063751/1000000000000000000),(2685822543134203/250000000000000000)⟩ ⟨(19681/62400),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_43 := job12.block.steps[43]'(by decide +kernel)
theorem s12_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_43 :=
  LocalHeight.absolute pe context job12 s12_43 b012_39 (19681/62400) (25006104066794833/25000000000000000) ⟨(12616025641025641/40000000000000000),(665995506852939737/500000000000000000),(157295222797484997/1000000000000000000),(3076291171819063751/1000000000000000000),(2275637297480951/200000000000000000)⟩ ⟨(19681/62400),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_44 := job12.block.steps[44]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.000998853505, Lean charge ≤ 0.000998853505. -/
def b012_40 : PairBlock :=
  ⟨.square (9821/31200) (12591025641025641/40000000000000000) (665995379497984631/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(334583333333/1000000000000), (167916666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (19433/125000), (33013084521140679/25000000000000000), (95638492953107/100000000000000000), 4, 1143146334, (81678577747740357/500000000000000000), 20, [((334583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9821/31200), 700, (99885350539533/100000000000000000)⟩

theorem b012_40_check : b012_40.check r 265 = true := by decide +kernel

theorem b012_40_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12591025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((665995379497984631/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9821/31200):ℚ)*ℓ)) (Real.exp (((9821/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9821/31200) (3354/25) (166498844874496157808271807767/125000000000000000000000000000) (385041834614063909397411/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9821/31200) (3354/25) (166498844874496157808271807767/125000000000000000000000000000) (385041834614063909397411/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_44 :=
  LocalHeight.absolute pe context job12 s12_44 b012_40 (9821/31200) (25006104066794833/25000000000000000) ⟨(12591025641025641/40000000000000000),(665995379497984631/500000000000000000),(1953406339840007/15625000000000000),(3082217313038826619/1000000000000000000),(9078212944483251/1000000000000000000)⟩ ⟨(9821/31200),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_45 := job12.block.steps[45]'(by decide +kernel)
theorem s12_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_45 :=
  LocalHeight.absolute pe context job12 s12_45 b012_40 (9821/31200) (25006104066794833/25000000000000000) ⟨(12591025641025641/40000000000000000),(665995379497984631/500000000000000000),(35057751521690811/250000000000000000),(3082217313038826619/1000000000000000000),(5091454335077661/500000000000000000)⟩ ⟨(9821/31200),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_46 := job12.block.steps[46]'(by decide +kernel)
theorem s12_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_46 :=
  LocalHeight.absolute pe context job12 s12_46 b012_40 (9821/31200) (25006104066794833/25000000000000000) ⟨(12591025641025641/40000000000000000),(665995379497984631/500000000000000000),(74259119550283013/500000000000000000),(3082217313038826619/1000000000000000000),(10784688114393477/1000000000000000000)⟩ ⟨(9821/31200),0,(825426122483026149/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_47 := job12.block.steps[47]'(by decide +kernel)
theorem s12_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_47 :=
  LocalHeight.absolute pe context job12 s12_47 b012_40 (9821/31200) (25006104066794833/25000000000000000) ⟨(12591025641025641/40000000000000000),(665995379497984631/500000000000000000),(157295222797484997/1000000000000000000),(3082217313038826619/1000000000000000000),(11422030923799481/1000000000000000000)⟩ ⟨(9821/31200),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_48 := job12.block.steps[48]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.000868159849, Lean charge ≤ 0.000868159849. -/
def b012_41 : PairBlock :=
  ⟨.square (19603/62400) (12566025641025641/40000000000000000) (665995248533246811/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(335833333333/1000000000000), (168541666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (9697/62500), (330090532346082693/250000000000000000), (969822551305769/1000000000000000000), 4, 1096284223, (32671431830162611/200000000000000000), 20, [((335833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19603/62400), 700, (217039962190699/250000000000000000)⟩

theorem b012_41_check : b012_41.check r 265 = true := by decide +kernel

theorem b012_41_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12566025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((665995248533246811/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19603/62400):ℚ)*ℓ)) (Real.exp (((19603/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19603/62400) (3354/25) (332997624266623405677526642971/250000000000000000000000000000) (791911125531440824452343/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19603/62400) (3354/25) (332997624266623405677526642971/250000000000000000000000000000) (791911125531440824452343/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_48 :=
  LocalHeight.absolute pe context job12 s12_48 b012_41 (19603/62400) (25006104066794833/25000000000000000) ⟨(12566025641025641/40000000000000000),(665995248533246811/500000000000000000),(1953406339840007/15625000000000000),(1544083165481560929/500000000000000000),(9113262248923929/1000000000000000000)⟩ ⟨(19603/62400),0,(189327894606199057/250000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_49 := job12.block.steps[49]'(by decide +kernel)
theorem s12_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_49 :=
  LocalHeight.absolute pe context job12 s12_49 b012_41 (19603/62400) (25006104066794833/25000000000000000) ⟨(12566025641025641/40000000000000000),(665995248533246811/500000000000000000),(35057751521690811/250000000000000000),(1544083165481560929/500000000000000000),(408888920035127/40000000000000000)⟩ ⟨(19603/62400),0,(100258303438730109/125000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_50 := job12.block.steps[50]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00116023141, Lean charge ≤ 0.00116023141. -/
def b012_42 : PairBlock :=
  ⟨.square (1177617583333333333333335377/3759730000000000000000006500) (313218657545444309/1000000000000000000) (332997523157703853/250000000000000000) (25006104066794833/25000000000000000),
   ⟨(10031495701/31250000000), (17139672707/50000000000), (1000000000000000001/1000000000000000000), (21/50), (152763/1000000), (329762484522690891/250000000000000000), (1079171825769703/1000000000000000000), 4, 795661243, (163357192840799503/1000000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (1177617583333333333333335377/3759730000000000000000006500), 700, (1160231405041891/1000000000000000000)⟩

theorem b012_42_check : b012_42.check r 265 = true := by decide +kernel

theorem b012_42_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((313218657545444309/1000000000000000000):ℚ):ℝ)*ℓ + (((332997523157703853/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1177617583333333333333335377/3759730000000000000000006500):ℚ)*ℓ)) (Real.exp (((1177617583333333333333335377/3759730000000000000000006500):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1177617583333333333333335377/3759730000000000000000006500) (3354/25) (166498761578851926602256726603/125000000000000000000000000000) (412807049357799247757799/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1177617583333333333333335377/3759730000000000000000006500) (3354/25) (166498761578851926602256726603/125000000000000000000000000000) (412807049357799247757799/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_50 :=
  LocalHeight.absolute pe context job12 s12_50 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(88854347007437723/1000000000000000000),(3097080127303940431/1000000000000000000),(6514505688046249/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(319225559945387279/500000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_51 := job12.block.steps[51]'(by decide +kernel)
theorem s12_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_51 :=
  LocalHeight.absolute pe context job12 s12_51 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(18821074628546003/200000000000000000),(3097080127303940431/1000000000000000000),(6899493488627099/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(32852280946513111/50000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_52 := job12.block.steps[52]'(by decide +kernel)
theorem s12_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_52 :=
  LocalHeight.absolute pe context job12 s12_52 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(52778362104054701/500000000000000000),(3097080127303940431/1000000000000000000),(7739068525344031/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(695875049715379627/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_53 := job12.block.steps[53]'(by decide +kernel)
theorem s12_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_53 :=
  LocalHeight.absolute pe context job12 s12_53 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(59200774904996203/500000000000000000),(3097080127303940431/1000000000000000000),(4340404244072163/500000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(368499591858460253/500000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_54 := job12.block.steps[54]'(by decide +kernel)
theorem s12_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_54 :=
  LocalHeight.absolute pe context job12 s12_54 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(125398727252074549/1000000000000000000),(3097080127303940431/1000000000000000000),(9193818304567797/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(758463834943582863/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_55 := job12.block.steps[55]'(by decide +kernel)
theorem s12_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_55 :=
  LocalHeight.absolute pe context job12 s12_55 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(33202354237919567/250000000000000000),(3097080127303940431/1000000000000000000),(9737145466674711/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(780553631031272941/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_56 := job12.block.steps[56]'(by decide +kernel)
theorem s12_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_56 :=
  LocalHeight.absolute pe context job12 s12_56 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(148970526647246243/1000000000000000000),(3097080127303940431/1000000000000000000),(10922024367738541/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(413341007952948631/500000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_57 := job12.block.steps[57]'(by decide +kernel)
theorem s12_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_57 :=
  LocalHeight.absolute pe context job12 s12_57 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(83549112400788487/500000000000000000),(3097080127303940431/1000000000000000000),(76569293779261/6250000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(27360514073490101/31250000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_58 := job12.block.steps[58]'(by decide +kernel)
theorem s12_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_58 :=
  LocalHeight.absolute pe context job12 s12_58 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(88486615039351459/500000000000000000),(3097080127303940431/1000000000000000000),(6487544801174007/500000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(18020718297611963/20000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_59 := job12.block.steps[59]'(by decide +kernel)
theorem s12_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_59 :=
  LocalHeight.absolute pe context job12 s12_59 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(37486363726102187/200000000000000000),(3097080127303940431/1000000000000000000),(3435469646991801/250000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(23181950893609523/25000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_60 := job12.block.steps[60]'(by decide +kernel)
theorem s12_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_60 :=
  LocalHeight.absolute pe context job12 s12_60 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(210239735801245947/1000000000000000000),(3097080127303940431/1000000000000000000),(7707039671429421/500000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(61379837129323487/62500000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_61 := job12.block.steps[61]'(by decide +kernel)
theorem s12_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_61 :=
  LocalHeight.absolute pe context job12 s12_61 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(235823067997391317/1000000000000000000),(3097080127303940431/1000000000000000000),(1728976431184539/100000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(1040115230560229183/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_62 := job12.block.steps[62]'(by decide +kernel)
theorem s12_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_62 :=
  LocalHeight.absolute pe context job12 s12_62 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(249759505944039643/1000000000000000000),(3097080127303940431/1000000000000000000),(18311537667142733/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(107040795157373043/100000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_63 := job12.block.steps[63]'(by decide +kernel)
theorem s12_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_63 :=
  LocalHeight.absolute pe context job12 s12_63 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(66129886421989919/250000000000000000),(3097080127303940431/1000000000000000000),(4848423692876213/250000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(11015829295905327/10000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_64 := job12.block.steps[64]'(by decide +kernel)
theorem s12_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_64 :=
  LocalHeight.absolute pe context job12 s12_64 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(296707996571983379/1000000000000000000),(3097080127303940431/1000000000000000000),(21753645110859853/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(1166683185777070637/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_65 := job12.block.steps[65]'(by decide +kernel)
theorem s12_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_65 :=
  LocalHeight.absolute pe context job12 s12_65 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(332813346555536903/1000000000000000000),(3097080127303940431/1000000000000000000),(3050096185800941/125000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(247126134476481961/200000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_66 := job12.block.steps[66]'(by decide +kernel)
theorem s12_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_66 :=
  LocalHeight.absolute pe context job12 s12_66 b012_42 (1177617583333333333333335377/3759730000000000000000006500) (25006104066794833/25000000000000000) ⟨(313218657545444309/1000000000000000000),(332997523157703853/250000000000000000),(70496323971336729/200000000000000000),(3097080127303940431/1000000000000000000),(12921390988872551/500000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(50864706450423927/40000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_67 := job12.block.steps[67]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.000424824394, Lean charge ≤ 0.000424824394. -/
def b012_43 : PairBlock :=
  ⟨.square (2340774666666666666666670729/7519460000000000000000013000) (155647790311183693/500000000000000000) (1331989202886365781/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(10031495701/31250000000), (17139672707/50000000000), (1000000000000000001/1000000000000000000), (21/50), (38431/250000), (329898672369697107/250000000000000000), (1033775876767631/1000000000000000000), 4, 905150548, (40839294494909847/250000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (2340774666666666666666670729/7519460000000000000000013000), 700, (106206098444807/250000000000000000)⟩

theorem b012_43_check : b012_43.check r 265 = true := by decide +kernel

theorem b012_43_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((155647790311183693/500000000000000000):ℚ):ℝ)*ℓ + (((1331989202886365781/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2340774666666666666666670729/7519460000000000000000013000):ℚ)*ℓ)) (Real.exp (((2340774666666666666666670729/7519460000000000000000013000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (2340774666666666666666670729/7519460000000000000000013000) (3354/25) (332997300721591445416206403551/250000000000000000000000000000) (899759469518194597865483/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (2340774666666666666666670729/7519460000000000000000013000) (3354/25) (332997300721591445416206403551/250000000000000000000000000000) (899759469518194597865483/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_67 :=
  LocalHeight.absolute pe context job12 s12_67 b012_43 (2340774666666666666666670729/7519460000000000000000013000) (25006104066794833/25000000000000000) ⟨(155647790311183693/500000000000000000),(1331989202886365781/1000000000000000000),(129336190901329829/1000000000000000000),(3115636682788939073/1000000000000000000),(2399094603169331/250000000000000000)⟩ ⟨(2340774666666666666666670729/7519460000000000000000013000),0,(154055902354452977/200000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_68 := job12.block.steps[68]'(by decide +kernel)
theorem s12_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_68 :=
  LocalHeight.absolute pe context job12 s12_68 b012_43 (2340774666666666666666670729/7519460000000000000000013000) (25006104066794833/25000000000000000) ⟨(155647790311183693/500000000000000000),(1331989202886365781/1000000000000000000),(145074655964570201/1000000000000000000),(3115636682788939073/1000000000000000000),(10764127867250161/1000000000000000000)⟩ ⟨(2340774666666666666666670729/7519460000000000000000013000),0,(101975090866208809/125000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_69 := job12.block.steps[69]'(by decide +kernel)
theorem s12_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_69 :=
  LocalHeight.absolute pe context job12 s12_69 b012_43 (2340774666666666666666670729/7519460000000000000000013000) (25006104066794833/25000000000000000) ⟨(155647790311183693/500000000000000000),(1331989202886365781/1000000000000000000),(157295222797484997/1000000000000000000),(3115636682788939073/1000000000000000000),(2334171850820349/200000000000000000)⟩ ⟨(2340774666666666666666670729/7519460000000000000000013000),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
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
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.00214978924, Lean charge ≤ 0.00214978924. -/
def b013_44 : PairBlock :=
  ⟨.square (49988313500000000000000086777/160415146666666666666666944000) (4869037710388487/15625000000000000) (16649866970567343/12500000000000000) (25006104066794833/25000000000000000),
   ⟨(342793454139/1000000000000), (176843124997/500000000000), (1000000000000000001/1000000000000000000), (21/50), (37029/250000), (329014670285759511/250000000000000000), (1328443238080163/1000000000000000000), 4, 426551027, (3267145983078857/20000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (49988313500000000000000086777/160415146666666666666666944000), 700, (2149789239197619/1000000000000000000)⟩

theorem b013_44_check : b013_44.check r 265 = true := by decide +kernel

theorem b013_44_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((4869037710388487/15625000000000000):ℚ):ℝ)*ℓ + (((16649866970567343/12500000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((49988313500000000000000086777/160415146666666666666666944000):ℚ)*ℓ)) (Real.exp (((49988313500000000000000086777/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (49988313500000000000000086777/160415146666666666666666944000) (3354/25) (166498669705673430009979752651/125000000000000000000000000000) (443431442189996673415783/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (49988313500000000000000086777/160415146666666666666666944000) (3354/25) (166498669705673430009979752651/125000000000000000000000000000) (443431442189996673415783/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_0 :=
  LocalHeight.absolute pe context job13 s13_0 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(24302658145786773/125000000000000000),(62250120408905979/20000000000000000),(2879310859224513/200000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(944409170918183431/1000000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_1 := job13.block.steps[1]'(by decide +kernel)
theorem s13_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_1 :=
  LocalHeight.absolute pe context job13 s13_1 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(205910980402841321/1000000000000000000),(62250120408905979/20000000000000000),(15247347593391027/1000000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(30372328480659149/31250000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_2 := job13.block.steps[2]'(by decide +kernel)
theorem s13_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_2 :=
  LocalHeight.absolute pe context job13 s13_2 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(218079703442902279/1000000000000000000),(62250120408905979/20000000000000000),(3229684045942877/200000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(7814226000708547/7812500000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_3 := job13.block.steps[3]'(by decide +kernel)
theorem s13_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_3 :=
  LocalHeight.absolute pe context job13 s13_3 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(61154263414891641/250000000000000000),(62250120408905979/20000000000000000),(18113464552117347/1000000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(132416374146646247/125000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_4 := job13.block.steps[4]'(by decide +kernel)
theorem s13_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_4 :=
  LocalHeight.absolute pe context job13 s13_4 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(2743836404599383/10000000000000000),(62250120408905979/20000000000000000),(10158814094925703/500000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(560967143148749417/500000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_5 := job13.block.steps[5]'(by decide +kernel)
theorem s13_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_5 :=
  LocalHeight.absolute pe context job13 s13_5 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(3632486161254127/12500000000000000),(62250120408905979/20000000000000000),(10759169621837237/500000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(144326242169004049/125000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_6 := job13.block.steps[6]'(by decide +kernel)
theorem s13_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_6 :=
  LocalHeight.absolute pe context job13 s13_6 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(153886209129198147/500000000000000000),(62250120408905979/20000000000000000),(2279000872932341/100000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(594118623396167861/500000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_7 := job13.block.steps[7]'(by decide +kernel)
theorem s13_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_7 :=
  LocalHeight.absolute pe context job13 s13_7 b013_44 (49988313500000000000000086777/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(4869037710388487/15625000000000000),(16649866970567343/12500000000000000),(17261207935327233/50000000000000000),(62250120408905979/20000000000000000),(12781622269819571/500000000000000000)⟩ ⟨(49988313500000000000000086777/160415146666666666666666944000),0,(251691702786635439/200000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_8 := job13.block.steps[8]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.00088106118, Lean charge ≤ 0.00088106118. -/
def b013_45 : PairBlock :=
  ⟨.square (49679822833333333333333419577/160415146666666666666666944000) (61939067308357249/200000000000000000) (332997100473648791/250000000000000000) (25006104066794833/25000000000000000),
   ⟨(342793454139/1000000000000), (176843124997/500000000000), (1000000000000000001/1000000000000000000), (21/50), (74539/500000), (82295621516964291/62500000000000000), (318126161011903/250000000000000000), 4, 485312941, (163357271405846571/1000000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (49679822833333333333333419577/160415146666666666666666944000), 700, (881061179846091/1000000000000000000)⟩

theorem b013_45_check : b013_45.check r 265 = true := by decide +kernel

theorem b013_45_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((61939067308357249/200000000000000000):ℚ):ℝ)*ℓ + (((332997100473648791/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((49679822833333333333333419577/160415146666666666666666944000):ℚ)*ℓ)) (Real.exp (((49679822833333333333333419577/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (49679822833333333333333419577/160415146666666666666666944000) (3354/25) (16649855023682439561546674607/12500000000000000000000000000) (48325439186812817775131/50000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (49679822833333333333333419577/160415146666666666666666944000) (3354/25) (16649855023682439561546674607/12500000000000000000000000000) (48325439186812817775131/50000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_8 :=
  LocalHeight.absolute pe context job13 s13_8 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(67079608069098063/500000000000000000),(391406056596735743/125000000000000000),(10054157823822647/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(392255077250985139/500000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_9 := job13.block.steps[9]'(by decide +kernel)
theorem s13_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_9 :=
  LocalHeight.absolute pe context job13 s13_9 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(71043812263705593/500000000000000000),(391406056596735743/125000000000000000),(10648328478150081/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(807358533743361269/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_10 := job13.block.steps[10]'(by decide +kernel)
theorem s13_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_10 :=
  LocalHeight.absolute pe context job13 s13_10 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(150484578137712099/1000000000000000000),(391406056596735743/125000000000000000),(2255522568184069/200000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(830872358079328299/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_11 := job13.block.steps[11]'(by decide +kernel)
theorem s13_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_11 :=
  LocalHeight.absolute pe context job13 s13_11 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(84398257939872553/500000000000000000),(391406056596735743/125000000000000000),(12649945785447713/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(219993607303450701/250000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_12 := job13.block.steps[12]'(by decide +kernel)
theorem s13_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_12 :=
  LocalHeight.absolute pe context job13 s13_12 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(189336768762225441/1000000000000000000),(391406056596735743/125000000000000000),(14189273087486779/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(182027008961481/195312500000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_13 := job13.block.steps[13]'(by decide +kernel)
theorem s13_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_13 :=
  LocalHeight.absolute pe context job13 s13_13 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(50131501367391053/250000000000000000),(391406056596735743/125000000000000000),(15027816685325113/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(191824316881824349/200000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_14 := job13.block.steps[14]'(by decide +kernel)
theorem s13_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_14 :=
  LocalHeight.absolute pe context job13 s13_14 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(212376492598103981/1000000000000000000),(391406056596735743/125000000000000000),(15915915701622181/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(246763853732951671/250000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_15 := job13.block.steps[15]'(by decide +kernel)
theorem s13_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_15 :=
  LocalHeight.absolute pe context job13 s13_15 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(238219839195181007/1000000000000000000),(391406056596735743/125000000000000000),(17852667367755283/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(1045387437566049187/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_16 := job13.block.steps[16]'(by decide +kernel)
theorem s13_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_16 :=
  LocalHeight.absolute pe context job13 s13_16 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(267207971522383681/1000000000000000000),(391406056596735743/125000000000000000),(20025095515630937/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(1107166708260662099/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_17 := job13.block.steps[17]'(by decide +kernel)
theorem s13_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_17 :=
  LocalHeight.absolute pe context job13 s13_17 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(282999163391758679/1000000000000000000),(391406056596735743/125000000000000000),(10604259381702033/500000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(1139412262621703291/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_18 := job13.block.steps[18]'(by decide +kernel)
theorem s13_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_18 :=
  LocalHeight.absolute pe context job13 s13_18 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(14986178373373567/50000000000000000),(391406056596735743/125000000000000000),(11230939392687593/500000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(586298474532462987/500000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_19 := job13.block.steps[19]'(by decide +kernel)
theorem s13_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_19 :=
  LocalHeight.absolute pe context job13 s13_19 b013_45 (49679822833333333333333419577/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(61939067308357249/200000000000000000),(332997100473648791/250000000000000000),(336195871641136811/1000000000000000000),(391406056596735743/125000000000000000),(12597592809858597/500000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(1241893921391879427/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_20 := job13.block.steps[20]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000288014871, Lean charge ≤ 0.000288014871. -/
def b013_46 : PairBlock :=
  ⟨.square (49371332166666666666666752377/160415146666666666666666944000) (153886129809354661/500000000000000000) (66599368015566673/50000000000000000) (25006104066794833/25000000000000000),
   ⟨(342793454139/1000000000000), (176843124997/500000000000), (1000000000000000001/1000000000000000000), (21/50), (150039/1000000), (164671535932445763/125000000000000000), (609488022518079/500000000000000000), 4, 552095855, (20419655880157073/125000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (49371332166666666666666752377/160415146666666666666666944000), 700, (57602974103743/200000000000000000)⟩

theorem b013_46_check : b013_46.check r 265 = true := by decide +kernel

theorem b013_46_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((153886129809354661/500000000000000000):ℚ):ℝ)*ℓ + (((66599368015566673/50000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((49371332166666666666666752377/160415146666666666666666944000):ℚ)*ℓ)) (Real.exp (((49371332166666666666666752377/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (49371332166666666666666752377/160415146666666666666666944000) (3354/25) (66599368015566673040906400327/50000000000000000000000000000) (210661477775653031199891/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (49371332166666666666666752377/160415146666666666666666944000) (3354/25) (66599368015566673040906400327/50000000000000000000000000000) (210661477775653031199891/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_20 :=
  LocalHeight.absolute pe context job13 s13_20 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(130650690198691041/1000000000000000000),(1575108989796011283/500000000000000000),(9910115860818747/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(387091978543336473/500000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_21 := job13.block.steps[21]'(by decide +kernel)
theorem s13_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_21 :=
  LocalHeight.absolute pe context job13 s13_21 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(138371755199257373/1000000000000000000),(1575108989796011283/500000000000000000),(2099154813195511/200000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(796731592133342883/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_22 := job13.block.steps[22]'(by decide +kernel)
theorem s13_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_22 :=
  LocalHeight.absolute pe context job13 s13_22 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(146549112046826651/1000000000000000000),(1575108989796011283/500000000000000000),(2779010729823743/250000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(204983978320886717/250000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_23 := job13.block.steps[23]'(by decide +kernel)
theorem s13_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_23 :=
  LocalHeight.absolute pe context job13 s13_23 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(164382156795743599/1000000000000000000),(1575108989796011283/500000000000000000),(3117178747428871/250000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(13568619894416653/15625000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_24 := job13.block.steps[24]'(by decide +kernel)
theorem s13_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_24 :=
  LocalHeight.absolute pe context job13 s13_24 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(184385241885234283/1000000000000000000),(1575108989796011283/500000000000000000),(13985988955197027/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(459855511839506203/500000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_25 := job13.block.steps[25]'(by decide +kernel)
theorem s13_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_25 :=
  LocalHeight.absolute pe context job13 s13_25 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(195281858164688909/1000000000000000000),(1575108989796011283/500000000000000000),(14812519068861601/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(473248522841923527/500000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_26 := job13.block.steps[26]'(by decide +kernel)
theorem s13_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_26 :=
  LocalHeight.absolute pe context job13 s13_26 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(206822431873315549/1000000000000000000),(1575108989796011283/500000000000000000),(15687894640003853/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(974063194224485731/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_27 := job13.block.steps[27]'(by decide +kernel)
theorem s13_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_27 :=
  LocalHeight.absolute pe context job13 s13_27 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(115994962201521371/500000000000000000),(1575108989796011283/500000000000000000),(17596899227094703/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1031627415476046109/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_28 := job13.block.steps[28]'(by decide +kernel)
theorem s13_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_28 :=
  LocalHeight.absolute pe context job13 s13_28 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(130109980182167351/500000000000000000),(1575108989796011283/500000000000000000),(9869101925854409/500000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1092593510022836369/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_29 := job13.block.steps[29]'(by decide +kernel)
theorem s13_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_29 :=
  LocalHeight.absolute pe context job13 s13_29 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(5511963633523143/20000000000000000),(1575108989796011283/500000000000000000),(10452336330133887/500000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1124414628883346411/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_30 := job13.block.steps[30]'(by decide +kernel)
theorem s13_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_30 :=
  LocalHeight.absolute pe context job13 s13_30 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(11675408394784199/40000000000000000),(1575108989796011283/500000000000000000),(4428015257275941/200000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(115716251840123803/100000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_31 := job13.block.steps[31]'(by decide +kernel)
theorem s13_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_31 :=
  LocalHeight.absolute pe context job13 s13_31 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(65480738388660743/200000000000000000),(1575108989796011283/500000000000000000),(6208556027303819/250000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(612773681020999517/500000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_32 := job13.block.steps[32]'(by decide +kernel)
theorem s13_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_32 :=
  LocalHeight.absolute pe context job13 s13_32 b013_46 (49371332166666666666666752377/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(153886129809354661/500000000000000000),(66599368015566673/50000000000000000),(45905536608891791/125000000000000000),(1575108989796011283/500000000000000000),(13928106640855143/500000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(162246693174444221/125000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_33 := job13.block.steps[33]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 4.4967092e-05, Lean charge ≤ 4.4967092e-05. -/
def b013_47 : PairBlock :=
  ⟨.square (49062841500000000000000085177/160415146666666666666666944000) (305849182695632399/1000000000000000000) (665993112593651699/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(342793454139/1000000000000), (176843124997/500000000000), (1000000000000000001/1000000000000000000), (21/50), (151001/1000000), (41187132398520939/31250000000000000), (145955867159687/125000000000000000), 4, 628152896, (163357225602990681/1000000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (49062841500000000000000085177/160415146666666666666666944000), 700, (44967092026581/1000000000000000000)⟩

theorem b013_47_check : b013_47.check r 265 = true := by decide +kernel

theorem b013_47_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((305849182695632399/1000000000000000000):ℚ):ℝ)*ℓ + (((665993112593651699/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((49062841500000000000000085177/160415146666666666666666944000):ℚ)*ℓ)) (Real.exp (((49062841500000000000000085177/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (49062841500000000000000085177/160415146666666666666666944000) (3354/25) (332996556296825849746715624319/250000000000000000000000000000) (1147901058050084428125227/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (49062841500000000000000085177/160415146666666666666666944000) (3354/25) (332996556296825849746715624319/250000000000000000000000000000) (1147901058050084428125227/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_33 :=
  LocalHeight.absolute pe context job13 s13_33 b013_47 (49062841500000000000000085177/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(305849182695632399/1000000000000000000),(665993112593651699/500000000000000000),(134753063122886319/1000000000000000000),(396177344254700051/125000000000000000),(2069232689735037/200000000000000000)⟩ ⟨(49062841500000000000000085177/160415146666666666666666944000),0,(98280566094987273/125000000000000000),(1000000),(5)⟩
    b013_47_check rfl (b013_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_34 := job13.block.steps[34]'(by decide +kernel)
theorem s13_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_34 :=
  LocalHeight.absolute pe context job13 s13_34 b013_47 (49062841500000000000000085177/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(305849182695632399/1000000000000000000),(665993112593651699/500000000000000000),(142716566092636777/1000000000000000000),(396177344254700051/125000000000000000),(87660726096091/8000000000000000)⟩ ⟨(49062841500000000000000085177/160415146666666666666666944000),0,(32365736823702883/40000000000000000),(1000000),(5)⟩
    b013_47_check rfl (b013_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_35 := job13.block.steps[35]'(by decide +kernel)
theorem s13_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_35 :=
  LocalHeight.absolute pe context job13 s13_35 b013_47 (49062841500000000000000085177/160415146666666666666666944000) (25006104066794833/25000000000000000) ⟨(305849182695632399/1000000000000000000),(665993112593651699/500000000000000000),(157295222797484997/1000000000000000000),(396177344254700051/125000000000000000),(12076920902899777/1000000000000000000)⟩ ⟨(49062841500000000000000085177/160415146666666666666666944000),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b013_47_check rfl (b013_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid13 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job13.block.steps, PrimeHeightJob r job13 s := by
  intro s hs
  change s∈[s13_0,s13_1,s13_2,s13_3,s13_4,s13_5,s13_6,s13_7,s13_8,s13_9,s13_10,s13_11,s13_12,s13_13,s13_14,s13_15,s13_16,s13_17,s13_18,s13_19,s13_20,s13_21,s13_22,s13_23,s13_24,s13_25,s13_26,s13_27,s13_28,s13_29,s13_30,s13_31,s13_32,s13_33,s13_34,s13_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact s13_35_paid pe
#print axioms paid13
def s14_0 := job14.block.steps[0]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000660985117, Lean charge ≤ 0.000660985117. -/
def b014_48 : PairBlock :=
  ⟨.square (73671943166666666666666794603/240622720000000000000000416000) (306172015538128181/1000000000000000000) (1331986422626786641/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(353686249993/1000000000000), (364579045847/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (145393/1000000), (82124645331872091/62500000000000000), (375118222709303/250000000000000000), 4, 296016241, (163357400211759133/1000000000000000000), 20, [((353686249993/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73671943166666666666666794603/240622720000000000000000416000), 700, (660985116831063/1000000000000000000)⟩

theorem b014_48_check : b014_48.check r 265 = true := by decide +kernel

theorem b014_48_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((306172015538128181/1000000000000000000):ℚ):ℝ)*ℓ + (((1331986422626786641/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((73671943166666666666666794603/240622720000000000000000416000):ℚ)*ℓ)) (Real.exp (((73671943166666666666666794603/240622720000000000000000416000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (73671943166666666666666794603/240622720000000000000000416000) (3354/25) (332996605656696660447366969597/250000000000000000000000000000) (1131447767779850877676801/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (73671943166666666666666794603/240622720000000000000000416000) (3354/25) (332996605656696660447366969597/250000000000000000000000000000) (1131447767779850877676801/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_0 :=
  LocalHeight.absolute pe context job14 s14_0 b014_48 (73671943166666666666666794603/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(306172015538128181/1000000000000000000),(1331986422626786641/1000000000000000000),(7650443188835361/40000000000000000),(633235825806108479/200000000000000000),(14654794950285977/1000000000000000000)⟩ ⟨(73671943166666666666666794603/240622720000000000000000416000),0,(468351180484797373/500000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_1 := job14.block.steps[1]'(by decide +kernel)
theorem s14_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_1 :=
  LocalHeight.absolute pe context job14 s14_1 b014_48 (73671943166666666666666794603/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(306172015538128181/1000000000000000000),(1331986422626786641/1000000000000000000),(214534966172675411/1000000000000000000),(633235825806108479/200000000000000000),(2054760659823753/125000000000000000)⟩ ⟨(73671943166666666666666794603/240622720000000000000000416000),0,(24801466718150897/25000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_2 := job14.block.steps[2]'(by decide +kernel)
theorem s14_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_2 :=
  LocalHeight.absolute pe context job14 s14_2 b014_48 (73671943166666666666666794603/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(306172015538128181/1000000000000000000),(1331986422626786641/1000000000000000000),(443776056594669/1953125000000000),(633235825806108479/200000000000000000),(17409526950484977/1000000000000000000)⟩ ⟨(73671943166666666666666794603/240622720000000000000000416000),0,(255237942929657687/250000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_3 := job14.block.steps[3]'(by decide +kernel)
theorem s14_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_3 :=
  LocalHeight.absolute pe context job14 s14_3 b014_48 (73671943166666666666666794603/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(306172015538128181/1000000000000000000),(1331986422626786641/1000000000000000000),(240640969808796029/1000000000000000000),(633235825806108479/200000000000000000),(1843837791950307/100000000000000000)⟩ ⟨(73671943166666666666666794603/240622720000000000000000416000),0,(3283394902169533/3125000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_4 := job14.block.steps[4]'(by decide +kernel)
theorem s14_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_4 :=
  LocalHeight.absolute pe context job14 s14_4 b014_48 (73671943166666666666666794603/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(306172015538128181/1000000000000000000),(1331986422626786641/1000000000000000000),(53984744196811901/200000000000000000),(633235825806108479/200000000000000000),(20682079119349817/1000000000000000000)⟩ ⟨(73671943166666666666666794603/240622720000000000000000416000),0,(1112778790368870901/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_5 := job14.block.steps[5]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000374203551, Lean charge ≤ 0.000374203551. -/
def b014_49 : PairBlock :=
  ⟨.square (73440575166666666666666794203/240622720000000000000000416000) (305210477076589719/1000000000000000000) (266397165213118009/200000000000000000) (25006104066794833/25000000000000000),
   ⟨(353686249993/1000000000000), (364579045847/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (72937/500000), (82148593580268609/62500000000000000), (367135473243797/250000000000000000), 4, 315748269, (6534295182992541/40000000000000000), 20, [((353686249993/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73440575166666666666666794203/240622720000000000000000416000), 700, (187101775402023/500000000000000000)⟩

theorem b014_49_check : b014_49.check r 265 = true := by decide +kernel

theorem b014_49_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((305210477076589719/1000000000000000000):ℚ):ℝ)*ℓ + (((266397165213118009/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((73440575166666666666666794203/240622720000000000000000416000):ℚ)*ℓ)) (Real.exp (((73440575166666666666666794203/240622720000000000000000416000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (73440575166666666666666794203/240622720000000000000000416000) (3354/25) (5203069633068711116143277991/3906250000000000000000000000) (18455643762961285574003/15625000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (73440575166666666666666794203/240622720000000000000000416000) (3354/25) (5203069633068711116143277991/3906250000000000000000000000) (18455643762961285574003/15625000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_5 :=
  LocalHeight.absolute pe context job14 s14_5 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(178211801241372351/1000000000000000000),(158792386647755027/50000000000000000),(1373838816159101/100000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(113022928557417897/125000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_6 := job14.block.steps[6]'(by decide +kernel)
theorem s14_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_6 :=
  LocalHeight.absolute pe context job14 s14_6 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(188743585644195423/1000000000000000000),(158792386647755027/50000000000000000),(14550285808953901/1000000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(930517218734288951/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_7 := job14.block.steps[7]'(by decide +kernel)
theorem s14_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_7 :=
  LocalHeight.absolute pe context job14 s14_7 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(199897767003532717/1000000000000000000),(158792386647755027/50000000000000000),(963135261175207/62500000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(957617964572030701/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_8 := job14.block.steps[8]'(by decide +kernel)
theorem s14_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_8 :=
  LocalHeight.absolute pe context job14 s14_8 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(112111310739959113/500000000000000000),(158792386647755027/50000000000000000),(8642686362639923/500000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(1014210321940570289/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_9 := job14.block.steps[9]'(by decide +kernel)
theorem s14_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_9 :=
  LocalHeight.absolute pe context job14 s14_9 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(251507481734091513/1000000000000000000),(158792386647755027/50000000000000000),(96943843941269/5000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(1074147118355801961/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_10 := job14.block.steps[10]'(by decide +kernel)
theorem s14_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_10 :=
  LocalHeight.absolute pe context job14 s14_10 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(266370821618821227/1000000000000000000),(158792386647755027/50000000000000000),(10267293514880091/500000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(1105430997322060797/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_11 := job14.block.steps[11]'(by decide +kernel)
theorem s14_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_11 :=
  LocalHeight.absolute pe context job14 s14_11 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(70528135108225127/250000000000000000),(158792386647755027/50000000000000000),(679628740689837/31250000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(1137626000161810631/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_12 := job14.block.steps[12]'(by decide +kernel)
theorem s14_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_12 :=
  LocalHeight.absolute pe context job14 s14_12 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(316441820818871263/1000000000000000000),(158792386647755027/50000000000000000),(24394571710108633/1000000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(120485629401043529/100000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_13 := job14.block.steps[13]'(by decide +kernel)
theorem s14_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_13 :=
  LocalHeight.absolute pe context job14 s14_13 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(354948510298426421/1000000000000000000),(158792386647755027/50000000000000000),(2736306113226239/100000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(127605969713252023/100000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_14 := job14.block.steps[14]'(by decide +kernel)
theorem s14_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_14 :=
  LocalHeight.absolute pe context job14 s14_14 b014_49 (73440575166666666666666794203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(305210477076589719/1000000000000000000),(266397165213118009/200000000000000000),(187962452784068857/500000000000000000),(158792386647755027/50000000000000000),(2898013619933911/100000000000000000)⟩ ⟨(73440575166666666666666794203/240622720000000000000000416000),0,(328306039167821179/250000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_15 := job14.block.steps[15]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 7.1455638e-05, Lean charge ≤ 7.1455638e-05. -/
def b014_50 : PairBlock :=
  ⟨.square (72977839166666666666666793403/240622720000000000000000416000) (75821850038378199/250000000000000000) (26639691063131661/20000000000000000) (25006104066794833/25000000000000000),
   ⟨(353686249993/1000000000000), (364579045847/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (36709/250000), (82194972021448557/62500000000000000), (351675992850481/250000000000000000), 4, 359245932, (10209833880582269/62500000000000000), 20, [((353686249993/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (72977839166666666666666793403/240622720000000000000000416000), 700, (71455637985573/1000000000000000000)⟩

theorem b014_50_check : b014_50.check r 265 = true := by decide +kernel

theorem b014_50_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((75821850038378199/250000000000000000):ℚ):ℝ)*ℓ + (((26639691063131661/20000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((72977839166666666666666793403/240622720000000000000000416000):ℚ)*ℓ)) (Real.exp (((72977839166666666666666793403/240622720000000000000000416000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (72977839166666666666666793403/240622720000000000000000416000) (3354/25) (2081225864307161015656331901/1562500000000000000000000000) (8045230946328114556033/6250000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (72977839166666666666666793403/240622720000000000000000416000) (3354/25) (2081225864307161015656331901/1562500000000000000000000000) (8045230946328114556033/6250000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_15 :=
  LocalHeight.absolute pe context job14 s14_15 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(137938243051918153/1000000000000000000),(399420398272257477/125000000000000000),(10764669060848091/1000000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(397741275960856673/500000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_16 := job14.block.steps[16]'(by decide +kernel)
theorem s14_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_16 :=
  LocalHeight.absolute pe context job14 s14_16 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(77361730756323581/500000000000000000),(399420398272257477/125000000000000000),(6037291842645927/500000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(42124659568348247/50000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_17 := job14.block.steps[17]'(by decide +kernel)
theorem s14_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_17 :=
  LocalHeight.absolute pe context job14 s14_17 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(173551214027317639/1000000000000000000),(399420398272257477/125000000000000000),(13543897201947957/1000000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(111535252373698069/125000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_18 := job14.block.steps[18]'(by decide +kernel)
theorem s14_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_18 :=
  LocalHeight.absolute pe context job14 s14_18 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(22975946458263061/125000000000000000),(399420398272257477/125000000000000000),(3586075253834797/250000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(45913459399026031/50000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_19 := job14.block.steps[19]'(by decide +kernel)
theorem s14_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_19 :=
  LocalHeight.absolute pe context job14 s14_19 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(1946700493634819/10000000000000000),(399420398272257477/125000000000000000),(30384012600017/2000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(189002643480199381/200000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_20 := job14.block.steps[20]'(by decide +kernel)
theorem s14_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_20 :=
  LocalHeight.absolute pe context job14 s14_20 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(109179380655946993/500000000000000000),(399420398272257477/125000000000000000),(8520333991692711/500000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(125107583989234273/125000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_21 := job14.block.steps[21]'(by decide +kernel)
theorem s14_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_21 :=
  LocalHeight.absolute pe context job14 s14_21 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(244930069096746581/1000000000000000000),(399420398272257477/125000000000000000),(2389285848635859/125000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(1060008543942757951/1000000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_22 := job14.block.steps[22]'(by decide +kernel)
theorem s14_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_22 :=
  LocalHeight.absolute pe context job14 s14_22 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(2594047035683533/10000000000000000),(399420398272257477/125000000000000000),(506097099136187/25000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(1090880645562008533/1000000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_23 := job14.block.steps[23]'(by decide +kernel)
theorem s14_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_23 :=
  LocalHeight.absolute pe context job14 s14_23 b014_50 (72977839166666666666666793403/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(75821850038378199/250000000000000000),(26639691063131661/20000000000000000),(137367372821026723/500000000000000000),(399420398272257477/125000000000000000),(21440236956185133/1000000000000000000)⟩ ⟨(72977839166666666666666793403/240622720000000000000000416000),0,(1122651878290942701/1000000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_24 := job14.block.steps[24]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 1.37373906e-05, Lean charge ≤ 1.37373906e-05. -/
def b014_51 : PairBlock :=
  ⟨.square (72746471166666666666666793003/240622720000000000000000416000) (60465172338394867/200000000000000000) (665991937227400611/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(353686249993/1000000000000), (364579045847/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (36829/250000), (4110868874811693/3125000000000000), (17210375062769/12500000000000000), 4, 383141358, (163357325118839301/1000000000000000000), 20, [((353686249993/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (72746471166666666666666793003/240622720000000000000000416000), 700, (6868695276781/500000000000000000)⟩

theorem b014_51_check : b014_51.check r 265 = true := by decide +kernel

theorem b014_51_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((60465172338394867/200000000000000000):ℚ):ℝ)*ℓ + (((665991937227400611/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((72746471166666666666666793003/240622720000000000000000416000):ℚ)*ℓ)) (Real.exp (((72746471166666666666666793003/240622720000000000000000416000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (72746471166666666666666793003/240622720000000000000000416000) (3354/25) (332995968613700305548697635651/250000000000000000000000000000) (1343795433231483767454783/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (72746471166666666666666793003/240622720000000000000000416000) (3354/25) (332995968613700305548697635651/250000000000000000000000000000) (1343795433231483767454783/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_24 :=
  LocalHeight.absolute pe context job14 s14_24 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(9069409258653491/50000000000000000),(3205211134374329469/1000000000000000000),(14242806632169899/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(456102880943183537/500000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_25 := job14.block.steps[25]'(by decide +kernel)
theorem s14_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_25 :=
  LocalHeight.absolute pe context job14 s14_25 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(8138426955869253/40000000000000000),(3205211134374329469/1000000000000000000),(15975963554611701/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(120764299238616891/125000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_26 := job14.block.steps[26]'(by decide +kernel)
theorem s14_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_26 :=
  LocalHeight.absolute pe context job14 s14_26 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(215484591151409793/1000000000000000000),(3205211134374329469/1000000000000000000),(16920095214874997/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(248562971434653071/250000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_27 := job14.block.steps[27]'(by decide +kernel)
theorem s14_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_27 :=
  LocalHeight.absolute pe context job14 s14_27 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(228219085951018319/1000000000000000000),(3205211134374329469/1000000000000000000),(17920022232261163/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(511604432418778827/500000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_28 := job14.block.steps[28]'(by decide +kernel)
theorem s14_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_28 :=
  LocalHeight.absolute pe context job14 s14_28 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(127995130938065363/500000000000000000),(3205211134374329469/1000000000000000000),(20100646556121881/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(1083677448222397851/1000000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_29 := job14.block.steps[29]'(by decide +kernel)
theorem s14_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_29 :=
  LocalHeight.absolute pe context job14 s14_29 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(143570407142623093/500000000000000000),(3205211134374329469/1000000000000000000),(22546623365609119/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(286929886004321813/250000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_30 := job14.block.steps[30]'(by decide +kernel)
theorem s14_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_30 :=
  LocalHeight.absolute pe context job14 s14_30 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(304109977540643541/1000000000000000000),(3205211134374329469/1000000000000000000),(23879061367156697/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(1181146174958872419/1000000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_31 := job14.block.steps[31]'(by decide +kernel)
theorem s14_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_31 :=
  LocalHeight.absolute pe context job14 s14_31 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(322081967587854181/1000000000000000000),(3205211134374329469/1000000000000000000),(6322560617282821/250000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(243109267223380453/200000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_32 := job14.block.steps[32]'(by decide +kernel)
theorem s14_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_32 :=
  LocalHeight.absolute pe context job14 s14_32 b014_51 (72746471166666666666666793003/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(60465172338394867/200000000000000000),(665991937227400611/500000000000000000),(180637493320979509/500000000000000000),(3205211134374329469/1000000000000000000),(28367722908036093/1000000000000000000)⟩ ⟨(72746471166666666666666793003/240622720000000000000000416000),0,(643690744376210539/500000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_33 := job14.block.steps[33]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b014_52 : PairBlock :=
  ⟨.square (72283735166666666666666792203/240622720000000000000000416000) (300402784768897411/1000000000000000000) (1331982426278795001/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(353686249993/1000000000000), (364579045847/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (74139/500000), (13161737529291567/10000000000000000), (52754156902811/40000000000000000), 4, 435923130, (8167864711345033/50000000000000000), 20, [((353686249993/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (72283735166666666666666792203/240622720000000000000000416000), 700, (0)⟩

theorem b014_52_check : b014_52.check r 265 = true := by decide +kernel

theorem b014_52_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((300402784768897411/1000000000000000000):ℚ):ℝ)*ℓ + (((1331982426278795001/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((72283735166666666666666792203/240622720000000000000000416000):ℚ)*ℓ)) (Real.exp (((72283735166666666666666792203/240622720000000000000000416000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (72283735166666666666666792203/240622720000000000000000416000) (3354/25) (41624450821212343798887236883/31250000000000000000000000000) (183059595885400370921039/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (72283735166666666666666792203/240622720000000000000000416000) (3354/25) (41624450821212343798887236883/31250000000000000000000000000) (183059595885400370921039/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_33 :=
  LocalHeight.absolute pe context job14 s14_33 b014_52 (72283735166666666666666792203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(300402784768897411/1000000000000000000),(1331982426278795001/1000000000000000000),(1403968053679079/10000000000000000),(645018054467393273/200000000000000000),(11161170685606899/1000000000000000000)⟩ ⟨(72283735166666666666666792203/240622720000000000000000416000),0,(32101617636567283/40000000000000000),(1000000),(5)⟩
    b014_52_check rfl (b014_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_34 := job14.block.steps[34]'(by decide +kernel)
theorem s14_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_34 :=
  LocalHeight.absolute pe context job14 s14_34 b014_52 (72283735166666666666666792203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(300402784768897411/1000000000000000000),(1331982426278795001/1000000000000000000),(148693836623302963/1000000000000000000),(645018054467393273/200000000000000000),(11820762488872013/1000000000000000000)⟩ ⟨(72283735166666666666666792203/240622720000000000000000416000),0,(165182788247668863/200000000000000000),(1000000),(5)⟩
    b014_52_check rfl (b014_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_35 := job14.block.steps[35]'(by decide +kernel)
theorem s14_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_35 :=
  LocalHeight.absolute pe context job14 s14_35 b014_52 (72283735166666666666666792203/240622720000000000000000416000) (25006104066794833/25000000000000000) ⟨(300402784768897411/1000000000000000000),(1331982426278795001/1000000000000000000),(157295222797484997/1000000000000000000),(645018054467393273/200000000000000000),(12504549694508881/1000000000000000000)⟩ ⟨(72283735166666666666666792203/240622720000000000000000416000),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b014_52_check rfl (b014_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 15 (absolute), plan cells all; engine pair fee 0.000110331573, Lean charge ≤ 0.000110331573. -/
def b015_53 : PairBlock :=
  ⟨.square (144722832166666666666666918081/481245440000000000000000832000) (150362808805696597/500000000000000000) (665991339084719219/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(182289522923/500000000000), (375471841701/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (14267/100000), (327915660304633533/250000000000000000), (1694779898455489/1000000000000000000), 4, 205428212, (20419693229156171/125000000000000000), 20, [((182289522923/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (144722832166666666666666918081/481245440000000000000000832000), 700, (5516578649667/50000000000000000)⟩

theorem b015_53_check : b015_53.check r 265 = true := by decide +kernel

theorem b015_53_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((150362808805696597/500000000000000000):ℚ):ℝ)*ℓ + (((665991339084719219/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((144722832166666666666666918081/481245440000000000000000832000):ℚ)*ℓ)) (Real.exp (((144722832166666666666666918081/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (144722832166666666666666918081/481245440000000000000000832000) (3354/25) (83248917385589902396605738357/62500000000000000000000000000) (360871470032534464753881/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (144722832166666666666666918081/481245440000000000000000832000) (3354/25) (83248917385589902396605738357/62500000000000000000000000000) (360871470032534464753881/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_0 :=
  LocalHeight.absolute pe context job15 s15_0 b015_53 (144722832166666666666666918081/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(150362808805696597/500000000000000000),(665991339084719219/500000000000000000),(188152260940744973/1000000000000000000),(80543397362456631/25000000000000000),(14926529703180701/1000000000000000000)⟩ ⟨(144722832166666666666666918081/481245440000000000000000832000),0,(464529221054136369/500000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_1 := job15.block.steps[1]'(by decide +kernel)
theorem s15_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_1 :=
  LocalHeight.absolute pe context job15 s15_1 b015_53 (144722832166666666666666918081/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(150362808805696597/500000000000000000),(665991339084719219/500000000000000000),(211047846196110287/1000000000000000000),(80543397362456631/25000000000000000),(16742886475494719/1000000000000000000)⟩ ⟨(144722832166666666666666918081/481245440000000000000000832000),0,(983963017123787919/1000000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_2 := job15.block.steps[2]'(by decide +kernel)
theorem s15_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_2 :=
  LocalHeight.absolute pe context job15 s15_2 b015_53 (144722832166666666666666918081/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(150362808805696597/500000000000000000),(665991339084719219/500000000000000000),(118364757248504277/500000000000000000),(80543397362456631/25000000000000000),(2347533662425647/125000000000000000)⟩ ⟨(144722832166666666666666918081/481245440000000000000000832000),0,(41684491531890753/40000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_3 := job15.block.steps[3]'(by decide +kernel)
theorem s15_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_3 :=
  LocalHeight.absolute pe context job15 s15_3 b015_53 (144722832166666666666666918081/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(150362808805696597/500000000000000000),(665991339084719219/500000000000000000),(250719520720505911/1000000000000000000),(80543397362456631/25000000000000000),(9945063520603801/500000000000000000)⟩ ⟨(144722832166666666666666918081/481245440000000000000000832000),0,(1072463172397992063/1000000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_4 := job15.block.steps[4]'(by decide +kernel)
theorem s15_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_4 :=
  LocalHeight.absolute pe context job15 s15_4 b015_53 (144722832166666666666666918081/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(150362808805696597/500000000000000000),(665991339084719219/500000000000000000),(33192036808276039/125000000000000000),(80543397362456631/25000000000000000),(10532787027923721/500000000000000000)⟩ ⟨(144722832166666666666666918081/481245440000000000000000832000),0,(551849003733209139/500000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_5 := job15.block.steps[5]'(by decide +kernel)
theorem s15_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_5 :=
  LocalHeight.absolute pe context job15 s15_5 b015_53 (144722832166666666666666918081/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(150362808805696597/500000000000000000),(665991339084719219/500000000000000000),(297848469924251413/1000000000000000000),(80543397362456631/25000000000000000),(4725793898135933/200000000000000000)⟩ ⟨(144722832166666666666666918081/481245440000000000000000832000),0,(11689232584289971/10000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_6 := job15.block.steps[6]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 3.08170374e-05, Lean charge ≤ 3.08170374e-05. -/
def b015_54 : PairBlock :=
  ⟨.square (144260096166666666666666917281/481245440000000000000000832000) (74941019787463683/250000000000000000) (332995479271167151/250000000000000000) (25006104066794833/25000000000000000),
   ⟨(182289522923/500000000000), (375471841701/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (143151/1000000), (164011929110363241/125000000000000000), (829356963212253/500000000000000000), 4, 219121769, (6534300643839441/40000000000000000), 20, [((182289522923/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (144260096166666666666666917281/481245440000000000000000832000), 700, (15408518699009/500000000000000000)⟩

theorem b015_54_check : b015_54.check r 265 = true := by decide +kernel

theorem b015_54_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((74941019787463683/250000000000000000):ℚ):ℝ)*ℓ + (((332995479271167151/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((144260096166666666666666917281/481245440000000000000000832000):ℚ)*ℓ)) (Real.exp (((144260096166666666666666917281/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (144260096166666666666666917281/481245440000000000000000832000) (3354/25) (332995479271167151080585742659/250000000000000000000000000000) (1506909610949639804752447/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (144260096166666666666666917281/481245440000000000000000832000) (3354/25) (332995479271167151080585742659/250000000000000000000000000000) (1506909610949639804752447/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_6 :=
  LocalHeight.absolute pe context job15 s15_6 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(39329712949031433/200000000000000000),(3231747333143554323/1000000000000000000),(7848792396275997/500000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(47490168241876833/50000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_7 := job15.block.steps[7]'(by decide +kernel)
theorem s15_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_7 :=
  LocalHeight.absolute pe context job15 s15_7 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(52067476681181011/250000000000000000),(3231747333143554323/1000000000000000000),(16625265100638187/1000000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(977465807904744637/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_8 := job15.block.steps[8]'(by decide +kernel)
theorem s15_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_8 :=
  LocalHeight.absolute pe context job15 s15_8 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(55144508813651889/250000000000000000),(3231747333143554323/1000000000000000000),(17607768540141337/1000000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(1005933902736070559/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_9 := job15.block.steps[9]'(by decide +kernel)
theorem s15_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_9 :=
  LocalHeight.absolute pe context job15 s15_9 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(247419398660935843/1000000000000000000),(3231747333143554323/1000000000000000000),(2468799476642197/125000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(532690793765985297/500000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_10 := job15.block.steps[10]'(by decide +kernel)
theorem s15_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_10 :=
  LocalHeight.absolute pe context job15 s15_10 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(17345437059009137/62500000000000000),(3231747333143554323/1000000000000000000),(22153751844608877/1000000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(141042806585616281/125000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_11 := job15.block.steps[11]'(by decide +kernel)
theorem s15_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_11 :=
  LocalHeight.absolute pe context job15 s15_11 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(58785601622850309/200000000000000000),(3231747333143554323/1000000000000000000),(5865743078596511/250000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(1161204737672780981/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_12 := job15.block.steps[12]'(by decide +kernel)
theorem s15_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_12 :=
  LocalHeight.absolute pe context job15 s15_12 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(38912284277965133/125000000000000000),(3231747333143554323/1000000000000000000),(24849563797908707/1000000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(597512058322876931/500000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_13 := job15.block.steps[13]'(by decide +kernel)
theorem s15_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_13 :=
  LocalHeight.absolute pe context job15 s15_13 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(349179063652990389/1000000000000000000),(3231747333143554323/1000000000000000000),(13936709801518429/500000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(1265646467494679339/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_14 := job15.block.steps[14]'(by decide +kernel)
theorem s15_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_14 :=
  LocalHeight.absolute pe context job15 s15_14 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(195834716394788639/500000000000000000),(3231747333143554323/1000000000000000000),(31265237759720521/1000000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(670221194019888949/500000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_15 := job15.block.steps[15]'(by decide +kernel)
theorem s15_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_15 :=
  LocalHeight.absolute pe context job15 s15_15 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(207407962371156133/500000000000000000),(3231747333143554323/1000000000000000000),(33112919793652721/1000000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(1379481954140246681/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_16 := job15.block.steps[16]'(by decide +kernel)
theorem s15_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_16 :=
  LocalHeight.absolute pe context job15 s15_16 b015_54 (144260096166666666666666917281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(74941019787463683/250000000000000000),(332995479271167151/250000000000000000),(439330305135822909/1000000000000000000),(3231747333143554323/1000000000000000000),(35069794309175897/1000000000000000000)⟩ ⟨(144260096166666666666666917281/481245440000000000000000832000),0,(56786340950660017/40000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_17 := job15.block.steps[17]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b015_55 : PairBlock :=
  ⟨.square (10990145243589743589743608837/37018880000000000000000064000) (296879463765239347/1000000000000000000) (665989713622905673/500000000000000000) (25006104066794833/25000000000000000),
   ⟨(182289522923/500000000000), (375471841701/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (144593/1000000), (328334623177099443/250000000000000000), (1555125607633519/1000000000000000000), 4, 265890965, (163357437626449393/1000000000000000000), 20, [((182289522923/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (10990145243589743589743608837/37018880000000000000000064000), 700, (0)⟩

theorem b015_55_check : b015_55.check r 265 = true := by decide +kernel

theorem b015_55_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((296879463765239347/1000000000000000000):ℚ):ℝ)*ℓ + (((665989713622905673/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10990145243589743589743608837/37018880000000000000000064000):ℚ)*ℓ)) (Real.exp (((10990145243589743589743608837/37018880000000000000000064000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (10990145243589743589743608837/37018880000000000000000064000) (3354/25) (332994856811452836510197259039/250000000000000000000000000000) (1714396182387829934246987/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (10990145243589743589743608837/37018880000000000000000064000) (3354/25) (332994856811452836510197259039/250000000000000000000000000000) (1714396182387829934246987/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_17 :=
  LocalHeight.absolute pe context job15 s15_17 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(100492677785922547/1000000000000000000),(40776981258169709/12500000000000000),(81734399119867/10000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(678977718684176823/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_18 := job15.block.steps[18]'(by decide +kernel)
theorem s15_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_18 :=
  LocalHeight.absolute pe context job15 s15_18 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(56360638716634803/500000000000000000),(40776981258169709/12500000000000000),(71625289041727/7812500000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(89887908870437057/125000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_19 := job15.block.steps[19]'(by decide +kernel)
theorem s15_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_19 :=
  LocalHeight.absolute pe context job15 s15_19 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(11938276776818913/100000000000000000),(40776981258169709/12500000000000000),(1941968112261103/200000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(740046714658153501/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_20 := job15.block.steps[20]'(by decide +kernel)
theorem s15_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_20 :=
  LocalHeight.absolute pe context job15 s15_20 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(12643793225667293/100000000000000000),(40776981258169709/12500000000000000),(2056732619061583/200000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(761600123362709013/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_21 := job15.block.steps[21]'(by decide +kernel)
theorem s15_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_21 :=
  LocalHeight.absolute pe context job15 s15_21 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(141823718443990893/1000000000000000000),(40776981258169709/12500000000000000),(5767522899856807/500000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(8066084126260881/10000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_22 := job15.block.steps[22]'(by decide +kernel)
theorem s15_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_22 :=
  LocalHeight.absolute pe context job15 s15_22 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(159081746705952329/1000000000000000000),(40776981258169709/12500000000000000),(12938704853351351/1000000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(170855311432065983/200000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_23 := job15.block.steps[23]'(by decide +kernel)
theorem s15_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_23 :=
  LocalHeight.absolute pe context job15 s15_23 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(168483002105769519/1000000000000000000),(40776981258169709/12500000000000000),(13703343609135511/1000000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(175831368056194747/200000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_24 := job15.block.steps[24]'(by decide +kernel)
theorem s15_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_24 :=
  LocalHeight.absolute pe context job15 s15_24 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(178439843579556343/1000000000000000000),(40776981258169709/12500000000000000),(14513170228270283/1000000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(452380873228015543/500000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_25 := job15.block.steps[25]'(by decide +kernel)
theorem s15_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_25 :=
  LocalHeight.absolute pe context job15 s15_25 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(100076779504914611/500000000000000000),(40776981258169709/12500000000000000),(3255845348697223/200000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(958230459432511937/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_26 := job15.block.steps[26]'(by decide +kernel)
theorem s15_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_26 :=
  LocalHeight.absolute pe context job15 s15_26 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(224509539913601361/1000000000000000000),(40776981258169709/12500000000000000),(18260188449358421/1000000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(31714344169227137/31250000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_27 := job15.block.steps[27]'(by decide +kernel)
theorem s15_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_27 :=
  LocalHeight.absolute pe context job15 s15_27 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(118888691095234607/500000000000000000),(40776981258169709/12500000000000000),(3867862193708097/200000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(1044416162525436751/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_28 := job15.block.steps[28]'(by decide +kernel)
theorem s15_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_28 :=
  LocalHeight.absolute pe context job15 s15_28 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(50365862852073169/200000000000000000),(40776981258169709/12500000000000000),(10241103200417717/500000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(1074834145556349191/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_29 := job15.block.steps[29]'(by decide +kernel)
theorem s15_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_29 :=
  LocalHeight.absolute pe context job15 s15_29 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(28247353562459497/100000000000000000),(40776981258169709/12500000000000000),(22974613882539863/1000000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(569176814307469213/500000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_30 := job15.block.steps[30]'(by decide +kernel)
theorem s15_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_30 :=
  LocalHeight.absolute pe context job15 s15_30 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(316846744242662923/1000000000000000000),(40776981258169709/12500000000000000),(25770313643078219/1000000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(1205626923128728477/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_31 := job15.block.steps[31]'(by decide +kernel)
theorem s15_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_31 :=
  LocalHeight.absolute pe context job15 s15_31 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(167785719552466297/500000000000000000),(40776981258169709/12500000000000000),(27293262097622103/1000000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(1240740071129679367/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_32 := job15.block.steps[32]'(by decide +kernel)
theorem s15_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_32 :=
  LocalHeight.absolute pe context job15 s15_32 b015_55 (10990145243589743589743608837/37018880000000000000000064000) (25006104066794833/25000000000000000) ⟨(296879463765239347/1000000000000000000),(665989713622905673/500000000000000000),(355402707425999063/1000000000000000000),(40776981258169709/12500000000000000),(14453106125263977/500000000000000000)⟩ ⟨(10990145243589743589743608837/37018880000000000000000064000),0,(1276875868126670499/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_33 := job15.block.steps[33]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b015_56 : PairBlock :=
  ⟨.square (141946416166666666666666913281/481245440000000000000000832000) (36869548355270303/125000000000000000) (1331977579682294539/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(182289522923/500000000000), (375471841701/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (29111/200000), (328531074641960121/250000000000000000), (1489641786013293/1000000000000000000), 4, 302520257, (16335739311202933/100000000000000000), 20, [((182289522923/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (141946416166666666666666913281/481245440000000000000000832000), 700, (0)⟩

theorem b015_56_check : b015_56.check r 265 = true := by decide +kernel

theorem b015_56_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((36869548355270303/125000000000000000):ℚ):ℝ)*ℓ + (((1331977579682294539/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((141946416166666666666666913281/481245440000000000000000832000):ℚ)*ℓ)) (Real.exp (((141946416166666666666666913281/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (141946416166666666666666913281/481245440000000000000000832000) (3354/25) (1040607484126792608650695203/781250000000000000000000000) (5838624402463783101599/3125000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (141946416166666666666666913281/481245440000000000000000832000) (3354/25) (1040607484126792608650695203/781250000000000000000000000) (5838624402463783101599/3125000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_33 :=
  LocalHeight.absolute pe context job15 s15_33 b015_56 (141946416166666666666666913281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(36869548355270303/125000000000000000),(1331977579682294539/1000000000000000000),(8632171923510139/62500000000000000),(1641376302226461253/500000000000000000),(5687770044514251/500000000000000000)⟩ ⟨(141946416166666666666666913281/481245440000000000000000832000),0,(198997836141041451/250000000000000000),(1000000),(5)⟩
    b015_56_check rfl (b015_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_34 := job15.block.steps[34]'(by decide +kernel)
theorem s15_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_34 :=
  LocalHeight.absolute pe context job15 s15_34 b015_56 (141946416166666666666666913281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(36869548355270303/125000000000000000),(1331977579682294539/1000000000000000000),(154921447839531747/1000000000000000000),(1641376302226461253/500000000000000000),(12759789455110803/1000000000000000000)⟩ ⟨(141946416166666666666666913281/481245440000000000000000832000),0,(210758013033183293/250000000000000000),(1000000),(5)⟩
    b015_56_check rfl (b015_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_35 := job15.block.steps[35]'(by decide +kernel)
theorem s15_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_35 :=
  LocalHeight.absolute pe context job15 s15_35 b015_56 (141946416166666666666666913281/481245440000000000000000832000) (25006104066794833/25000000000000000) ⟨(36869548355270303/125000000000000000),(1331977579682294539/1000000000000000000),(157295222797484997/1000000000000000000),(1641376302226461253/500000000000000000),(1619412574227269/125000000000000000)⟩ ⟨(141946416166666666666666913281/481245440000000000000000832000),0,(106183269288659417/125000000000000000),(1000000),(5)⟩
    b015_56_check rfl (b015_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
def s44_0 := job44.block.steps[0]'(by decide +kernel)
/-- plan block 44 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b044_57 : PairBlock :=
  ⟨.square (18494341247747747747747780329/104053068108108108108108288000) (177739509117911503/1000000000000000000) (1327761747317944657/1000000000000000000) (25006104066794833/25000000000000000),
   ⟨(152076338267/250000000000), (122750350199/200000000000), (1000000000000000001/1000000000000000000), (21/50), (85023/1000000), (66509270430310743/62500000000000000), (5580243189896419/250000000000000000), 2, 89920, (16437958514255377/100000000000000000), 20, [((152076338267/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (18494341247747747747747780329/104053068108108108108108288000), 700, (0)⟩

theorem b044_57_check : b044_57.check r 265 = true := by decide +kernel

theorem b044_57_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((177739509117911503/1000000000000000000):ℚ):ℝ)*ℓ + (((1327761747317944657/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((18494341247747747747747780329/104053068108108108108108288000):ℚ)*ℓ)) (Real.exp (((18494341247747747747747780329/104053068108108108108108288000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (18494341247747747747747780329/104053068108108108108108288000) (3354/25) (331940436829486164427731491313/250000000000000000000000000000) (353187723504611857422836229/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (18494341247747747747747780329/104053068108108108108108288000) (3354/25) (331940436829486164427731491313/250000000000000000000000000000) (353187723504611857422836229/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s44_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_0 :=
  LocalHeight.absolute pe context job44 s44_0 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(101942453433742551/1000000000000000000),(266844654981887389/50000000000000000),(4433576318647233/200000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(85499335413595323/125000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_1 := job44.block.steps[1]'(by decide +kernel)
theorem s44_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_1 :=
  LocalHeight.absolute pe context job44 s44_1 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(114347471168121097/1000000000000000000),(266844654981887389/50000000000000000),(12432706472914219/500000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(724416723191117907/1000000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_2 := job44.block.steps[2]'(by decide +kernel)
theorem s44_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_2 :=
  LocalHeight.absolute pe context job44 s44_2 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(64131005886780031/500000000000000000),(266844654981887389/50000000000000000),(111564789511547/4000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(38361379236193973/50000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_3 := job44.block.steps[3]'(by decide +kernel)
theorem s44_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_3 :=
  LocalHeight.absolute pe context job44 s44_3 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(135841913023993587/1000000000000000000),(266844654981887389/50000000000000000),(369243546467099/12500000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(789572619672924991/1000000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_4 := job44.block.steps[4]'(by decide +kernel)
theorem s44_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_4 :=
  LocalHeight.absolute pe context job44 s44_4 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(8991860235377067/62500000000000000),(266844654981887389/50000000000000000),(31285178849311843/1000000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(812568440121365413/1000000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_5 := job44.block.steps[5]'(by decide +kernel)
theorem s44_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_5 :=
  LocalHeight.absolute pe context job44 s44_5 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(161376768069382133/1000000000000000000),(266844654981887389/50000000000000000),(35092161959652217/1000000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(215147201113374741/250000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_6 := job44.block.steps[6]'(by decide +kernel)
theorem s44_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_6 :=
  LocalHeight.absolute pe context job44 s44_6 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(181014138001022053/1000000000000000000),(266844654981887389/50000000000000000),(9840600855551363/250000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(113930878585452527/125000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_7 := job44.block.steps[7]'(by decide +kernel)
theorem s44_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_7 :=
  LocalHeight.absolute pe context job44 s44_7 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(38342306424850341/200000000000000000),(266844654981887389/50000000000000000),(20844301863651357/500000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(937992366880068029/1000000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_8 := job44.block.steps[8]'(by decide +kernel)
theorem s44_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_8 :=
  LocalHeight.absolute pe context job44 s44_8 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(40608222048623047/200000000000000000),(266844654981887389/50000000000000000),(44152275512517523/1000000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(482655410921679011/500000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_9 := job44.block.steps[9]'(by decide +kernel)
theorem s44_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_9 :=
  LocalHeight.absolute pe context job44 s44_9 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(227748467075671753/1000000000000000000),(266844654981887389/50000000000000000),(24762505124795419/500000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(511178902033237431/500000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_10 := job44.block.steps[10]'(by decide +kernel)
theorem s44_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_10 :=
  LocalHeight.absolute pe context job44 s44_10 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(255462375049129437/1000000000000000000),(266844654981887389/50000000000000000),(5555153413387969/100000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(54138804615267889/50000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_11 := job44.block.steps[11]'(by decide +kernel)
theorem s44_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_11 :=
  LocalHeight.absolute pe context job44 s44_11 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(270559437299269349/1000000000000000000),(266844654981887389/50000000000000000),(58834463640616897/1000000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(27857782121729839/25000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_12 := job44.block.steps[12]'(by decide +kernel)
theorem s44_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_12 :=
  LocalHeight.absolute pe context job44 s44_12 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(286548690771465999/1000000000000000000),(266844654981887389/50000000000000000),(62311404461609289/1000000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(17918201885337531/15625000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_13 := job44.block.steps[13]'(by decide +kernel)
theorem s44_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_13 :=
  LocalHeight.absolute pe context job44 s44_13 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(321417790651363701/1000000000000000000),(266844654981887389/50000000000000000),(69893859575883067/1000000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(121453529737627647/100000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_14 := job44.block.steps[14]'(by decide +kernel)
theorem s44_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_14 :=
  LocalHeight.absolute pe context job44 s44_14 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(180264994177895623/500000000000000000),(266844654981887389/50000000000000000),(783989969191443/10000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(257262140129269843/200000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_15 := job44.block.steps[15]'(by decide +kernel)
theorem s44_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_15 :=
  LocalHeight.absolute pe context job44 s44_15 b044_57 (18494341247747747747747780329/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(177739509117911503/1000000000000000000),(1327761747317944657/1000000000000000000),(381836232283895469/1000000000000000000),(266844654981887389/50000000000000000),(83032143137287871/1000000000000000000)⟩ ⟨(18494341247747747747747780329/104053068108108108108108288000),0,(1323773714403366599/1000000000000000000),(1000000),(3)⟩
    b044_57_check rfl (b044_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_16 := job44.block.steps[16]'(by decide +kernel)
/-- plan block 44 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b044_58 : PairBlock :=
  ⟨.square (18294239193693693693693725929/104053068108108108108108288000) (8790821609741729/50000000000000000) (3319/2500) (25006104066794833/25000000000000000),
   ⟨(152076338267/250000000000), (122750350199/200000000000), (1000000000000000001/1000000000000000000), (21/50), (17197/200000), (268856781798337467/250000000000000000), (21381072733887511/1000000000000000000), 2, 102308, (164247736376683293/1000000000000000000), 20, [((152076338267/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (18294239193693693693693725929/104053068108108108108108288000), 700, (0)⟩

theorem b044_58_check : b044_58.check r 265 = true := by decide +kernel

theorem b044_58_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((8790821609741729/50000000000000000):ℚ):ℝ)*ℓ + (((3319/2500):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((18294239193693693693693725929/104053068108108108108108288000):ℚ)*ℓ)) (Real.exp (((18294239193693693693693725929/104053068108108108108108288000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (18294239193693693693693725929/104053068108108108108108288000) (3354/25) (3319/2500) (192453108077504011794767747/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (18294239193693693693693725929/104053068108108108108108288000) (3354/25) (3319/2500) (192453108077504011794767747/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s44_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_16 :=
  LocalHeight.absolute pe context job44 s44_16 b044_58 (18294239193693693693693725929/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(8790821609741729/50000000000000000),(3319/2500),(70053644005315923/500000000000000000),(1078453823376616677/200000000000000000),(31101657934560637/1000000000000000000)⟩ ⟨(18294239193693693693693725929/104053068108108108108108288000),0,(100234115321340309/125000000000000000),(1000000),(3)⟩
    b044_58_check rfl (b044_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_17 := job44.block.steps[17]'(by decide +kernel)
theorem s44_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_17 :=
  LocalHeight.absolute pe context job44 s44_17 b044_58 (18294239193693693693693725929/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(8790821609741729/50000000000000000),(3319/2500),(157156449904868623/1000000000000000000),(1078453823376616677/200000000000000000),(6977261806366893/200000000000000000)⟩ ⟨(18294239193693693693693725929/104053068108108108108108288000),0,(84926121380704899/100000000000000000),(1000000),(3)⟩
    b044_58_check rfl (b044_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s44_18 := job44.block.steps[18]'(by decide +kernel)
theorem s44_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_18 :=
  LocalHeight.absolute pe context job44 s44_18 b044_58 (18294239193693693693693725929/104053068108108108108108288000) (25006104066794833/25000000000000000) ⟨(8790821609741729/50000000000000000),(3319/2500),(157232307856157797/1000000000000000000),(1078453823376616677/200000000000000000),(3490314832753501/100000000000000000)⟩ ⟨(18294239193693693693693725929/104053068108108108108108288000),0,(106183269288659417/125000000000000000),(1000000),(3)⟩
    b044_58_check rfl (b044_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid44 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job44.block.steps, PrimeHeightJob r job44 s := by
  intro s hs
  change s∈[s44_0,s44_1,s44_2,s44_3,s44_4,s44_5,s44_6,s44_7,s44_8,s44_9,s44_10,s44_11,s44_12,s44_13,s44_14,s44_15,s44_16,s44_17,s44_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s44_0_paid pe
  · exact s44_1_paid pe
  · exact s44_2_paid pe
  · exact s44_3_paid pe
  · exact s44_4_paid pe
  · exact s44_5_paid pe
  · exact s44_6_paid pe
  · exact s44_7_paid pe
  · exact s44_8_paid pe
  · exact s44_9_paid pe
  · exact s44_10_paid pe
  · exact s44_11_paid pe
  · exact s44_12_paid pe
  · exact s44_13_paid pe
  · exact s44_14_paid pe
  · exact s44_15_paid pe
  · exact s44_16_paid pe
  · exact s44_17_paid pe
  · exact s44_18_paid pe
#print axioms paid44
def s45_0 := job45.block.steps[0]'(by decide +kernel)
/-- plan block 45 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b045_59 : PairBlock :=
  ⟨.square (74867378833333333333333465297/427773724444444444444445184000) (175016310154544009/1000000000000000000) (3319/2500) (25006104066794833/25000000000000000),
   ⟨(306875875497/500000000000), (309599074461/500000000000), (1000000000000000001/1000000000000000000), (21/50), (41831/500000), (261834871680304509/250000000000000000), (23721709439898497/1000000000000000000), 2, 74913, (164597793966073597/1000000000000000000), 20, [((306875875497/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (74867378833333333333333465297/427773724444444444444445184000), 700, (0)⟩

theorem b045_59_check : b045_59.check r 265 = true := by decide +kernel

theorem b045_59_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((175016310154544009/1000000000000000000):ℚ):ℝ)*ℓ + (((3319/2500):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((74867378833333333333333465297/427773724444444444444445184000):ℚ)*ℓ)) (Real.exp (((74867378833333333333333465297/427773724444444444444445184000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (74867378833333333333333465297/427773724444444444444445184000) (3354/25) (3319/2500) (15957123484625070629949119/40000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (74867378833333333333333465297/427773724444444444444445184000) (3354/25) (3319/2500) (15957123484625070629949119/40000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s45_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_0 :=
  LocalHeight.absolute pe context job45 s45_0 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(113414343604845053/1000000000000000000),(541563472868864029/100000000000000000),(5078916900325607/200000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(180363720686334357/250000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_1 := job45.block.steps[1]'(by decide +kernel)
theorem s45_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_1 :=
  LocalHeight.absolute pe context job45 s45_1 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(120116792077469703/1000000000000000000),(541563472868864029/100000000000000000),(26895328487758227/1000000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(185616703924321667/250000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_2 := job45.block.steps[2]'(by decide +kernel)
theorem s45_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_2 :=
  LocalHeight.absolute pe context job45 s45_2 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(63607667603543417/500000000000000000),(541563472868864029/100000000000000000),(1139390478183323/40000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(764090708366934643/1000000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_3 := job45.block.steps[3]'(by decide +kernel)
theorem s45_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_3 :=
  LocalHeight.absolute pe context job45 s45_3 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(35673930204627351/250000000000000000),(541563472868864029/100000000000000000),(7987743051645973/250000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(809246183754457563/1000000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_4 := job45.block.steps[4]'(by decide +kernel)
theorem s45_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_4 :=
  LocalHeight.absolute pe context job45 s45_4 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(6402394398998419/40000000000000000),(541563472868864029/100000000000000000),(35838973363147367/1000000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(214267553168132671/250000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_5 := job45.block.steps[5]'(by decide +kernel)
theorem s45_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_5 :=
  LocalHeight.absolute pe context job45 s45_5 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(42379729735833683/250000000000000000),(541563472868864029/100000000000000000),(9489237372677533/250000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(882031859304209089/1000000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_6 := job45.block.steps[6]'(by decide +kernel)
theorem s45_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_6 :=
  LocalHeight.absolute pe context job45 s45_6 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(11221061250230231/62500000000000000),(541563472868864029/100000000000000000),(20100045836159461/500000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(45386024932644037/50000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_7 := job45.block.steps[7]'(by decide +kernel)
theorem s45_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_7 :=
  LocalHeight.absolute pe context job45 s45_7 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(2517302526214699/12500000000000000),(541563472868864029/100000000000000000),(22545949546152463/500000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(961364065034251399/1000000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_8 := job45.block.steps[8]'(by decide +kernel)
theorem s45_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_8 :=
  LocalHeight.absolute pe context job45 s45_8 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(225889935619302967/1000000000000000000),(541563472868864029/100000000000000000),(25289486654960669/500000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(509088902867560711/500000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_9 := job45.block.steps[9]'(by decide +kernel)
theorem s45_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_9 :=
  LocalHeight.absolute pe context job45 s45_9 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(119619677576733357/500000000000000000),(541563472868864029/100000000000000000),(53568039345423421/1000000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(1047831612645207697/1000000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_10 := job45.block.steps[10]'(by decide +kernel)
theorem s45_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_10 :=
  LocalHeight.absolute pe context job45 s45_10 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(63344421363139783/250000000000000000),(541563472868864029/100000000000000000),(2836687512150387/50000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(539174534287721527/500000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_11 := job45.block.steps[11]'(by decide +kernel)
theorem s45_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_11 :=
  LocalHeight.absolute pe context job45 s45_11 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(71052580661997733/250000000000000000),(541563472868864029/100000000000000000),(63637480280854413/1000000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(571038136535475183/500000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_12 := job45.block.steps[12]'(by decide +kernel)
theorem s45_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_12 :=
  LocalHeight.absolute pe context job45 s45_12 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(159397437377726407/500000000000000000),(541563472868864029/100000000000000000),(35690650443077759/500000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(241913912947452667/200000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_13 := job45.block.steps[13]'(by decide +kernel)
theorem s45_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_13 :=
  LocalHeight.absolute pe context job45 s45_13 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(337634698303961819/1000000000000000000),(541563472868864029/100000000000000000),(75599722259428229/1000000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(155599692470969161/125000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_14 := job45.block.steps[14]'(by decide +kernel)
theorem s45_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_14 :=
  LocalHeight.absolute pe context job45 s45_14 b045_59 (74867378833333333333333465297/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(175016310154544009/1000000000000000000),(3319/2500),(178793949536131081/500000000000000000),(541563472868864029/100000000000000000),(80067439718112231/1000000000000000000)⟩ ⟨(74867378833333333333333465297/427773724444444444444445184000),0,(320262877015351847/250000000000000000),(1000000),(3)⟩
    b045_59_check rfl (b045_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_15 := job45.block.steps[15]'(by decide +kernel)
/-- plan block 45 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b045_60 : PairBlock :=
  ⟨.square (74044737055555555555555686097/427773724444444444444445184000) (86546616615733543/500000000000000000) (3319/2500) (25006104066794833/25000000000000000),
   ⟨(306875875497/500000000000), (309599074461/500000000000), (1000000000000000001/1000000000000000000), (21/50), (84623/1000000), (132414235728169449/125000000000000000), (11361921423943517/500000000000000000), 2, 85222, (41109905869029387/250000000000000000), 20, [((306875875497/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (74044737055555555555555686097/427773724444444444444445184000), 700, (0)⟩

theorem b045_60_check : b045_60.check r 265 = true := by decide +kernel

theorem b045_60_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((86546616615733543/500000000000000000):ℚ):ℝ)*ℓ + (((3319/2500):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((74044737055555555555555686097/427773724444444444444445184000):ℚ)*ℓ)) (Real.exp (((74044737055555555555555686097/427773724444444444444445184000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3354/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (74044737055555555555555686097/427773724444444444444445184000) (3354/25) (3319/2500) (17390174155090787946843837/40000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (74044737055555555555555686097/427773724444444444444445184000) (3354/25) (3319/2500) (17390174155090787946843837/40000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s45_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_15 :=
  LocalHeight.absolute pe context job45 s45_15 b045_60 (74044737055555555555555686097/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(86546616615733543/500000000000000000),(3319/2500),(138963948582807017/1000000000000000000),(1094526087061858611/200000000000000000),(31772827518175293/1000000000000000000)⟩ ⟨(74044737055555555555555686097/427773724444444444444445184000),0,(399297197876322307/500000000000000000),(1000000),(3)⟩
    b045_60_check rfl (b045_60_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_16 := job45.block.steps[16]'(by decide +kernel)
theorem s45_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_16 :=
  LocalHeight.absolute pe context job45 s45_16 b045_60 (74044737055555555555555686097/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(86546616615733543/500000000000000000),(3319/2500),(155873981533204909/1000000000000000000),(1094526087061858611/200000000000000000),(8909787718925151/250000000000000000)⟩ ⟨(74044737055555555555555686097/427773724444444444444445184000),0,(845788935860446801/1000000000000000000),(1000000),(3)⟩
    b045_60_check rfl (b045_60_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_17 := job45.block.steps[17]'(by decide +kernel)
theorem s45_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_17 :=
  LocalHeight.absolute pe context job45 s45_17 b045_60 (74044737055555555555555686097/427773724444444444444445184000) (25006104066794833/25000000000000000) ⟨(86546616615733543/500000000000000000),(3319/2500),(157232307856157797/1000000000000000000),(1094526087061858611/200000000000000000),(17974859842232573/500000000000000000)⟩ ⟨(74044737055555555555555686097/427773724444444444444445184000),0,(106183269288659417/125000000000000000),(1000000),(3)⟩
    b045_60_check rfl (b045_60_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid45 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job45.block.steps, PrimeHeightJob r job45 s := by
  intro s hs
  change s∈[s45_0,s45_1,s45_2,s45_3,s45_4,s45_5,s45_6,s45_7,s45_8,s45_9,s45_10,s45_11,s45_12,s45_13,s45_14,s45_15,s45_16,s45_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s45_0_paid pe
  · exact s45_1_paid pe
  · exact s45_2_paid pe
  · exact s45_3_paid pe
  · exact s45_4_paid pe
  · exact s45_5_paid pe
  · exact s45_6_paid pe
  · exact s45_7_paid pe
  · exact s45_8_paid pe
  · exact s45_9_paid pe
  · exact s45_10_paid pe
  · exact s45_11_paid pe
  · exact s45_12_paid pe
  · exact s45_13_paid pe
  · exact s45_14_paid pe
  · exact s45_15_paid pe
  · exact s45_16_paid pe
  · exact s45_17_paid pe
#print axioms paid45
end
end ClosedCusp.Hybrid258.Collected.Point8
