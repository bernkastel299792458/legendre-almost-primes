import S8.RealRows.Dyadic250Plan
import S8.RealRows.Bank293Row250Block0
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row250Block1
import S8.RealRows.Bank293Row250Block2
import CapsGroup113
import CapsGroup109
import CapsGroup127
import S8.RealRows.CommonWheel250All
import Caps67u1
import S8.RealRows.Bank293Row250Block3
import S8.RealRows.ActualCoupon250J106K0End3PureD2
import S8.RealRows.ActualCoupon250J106K4End7PureD2
import S8.RealRows.ActualCoupon250J106K8End11PureD2
import S8.RealRows.ActualCoupon250J106K12End15PureD2
import S8.RealRows.ActualCoupon250J106K16End19PureD2
import S8.RealRows.ActualCoupon250J106K20End23PureD2
import S8.RealRows.ActualCoupon250J106K24End27PureD2
import S8.RealRows.ActualCoupon250J106K28End31PureD2
import S8.RealRows.ActualCoupon250J106K32End35PureD2
import S8.RealRows.ActualCoupon250J107K0End3PureD2
import S8.RealRows.ActualCoupon250J107K4End7PureD2
import S8.RealRows.ActualCoupon250J107K8End11PureD2
import S8.RealRows.ActualCoupon250J107K12End15PureD2
import S8.RealRows.ActualCoupon250J107K16End19PureD2
import S8.RealRows.ActualCoupon250J107K20End23PureD2
import S8.RealRows.Dyadic250Wheel0
import S8.RealRows.Dyadic250Wheel40
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s106_0 := job106.block.steps[0]'(by decide +kernel)
theorem s106_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_0 :=
  pointPaid context.row job106 s106_0 ⟨(31/500),(0),(33525094608616751/500000000000000000),(3165),(1)⟩ ⟨(31/500),(61/50),(146170264813941/125000000000000000),(7018841614801210761/500000000000000000),(896726765784099/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s106_1 := job106.block.steps[1]'(by decide +kernel)
theorem s106_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_1 :=
  S8FlexTree.price_substep r job106 _ s106_1 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K0End3PureD2.paid pe)
def s106_2 := job106.block.steps[2]'(by decide +kernel)
theorem s106_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_2 :=
  S8FlexTree.price_substep r job106 _ s106_2 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K0End3PureD2.paid pe)
def s106_3 := job106.block.steps[3]'(by decide +kernel)
theorem s106_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_3 :=
  S8FlexTree.price_substep r job106 _ s106_3 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K0End3PureD2.paid pe)
def s106_4 := job106.block.steps[4]'(by decide +kernel)
theorem s106_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_4 :=
  S8FlexTree.price_substep r job106 _ s106_4 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K4End7PureD2.paid pe)
def s106_5 := job106.block.steps[5]'(by decide +kernel)
theorem s106_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_5 :=
  S8FlexTree.price_substep r job106 _ s106_5 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K4End7PureD2.paid pe)
def s106_6 := job106.block.steps[6]'(by decide +kernel)
theorem s106_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_6 :=
  S8FlexTree.price_substep r job106 _ s106_6 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K4End7PureD2.paid pe)
def s106_7 := job106.block.steps[7]'(by decide +kernel)
theorem s106_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_7 :=
  S8FlexTree.price_substep r job106 _ s106_7 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K4End7PureD2.paid pe)
def s106_8 := job106.block.steps[8]'(by decide +kernel)
theorem s106_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_8 :=
  S8FlexTree.price_substep r job106 _ s106_8 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K8End11PureD2.paid pe)
def s106_9 := job106.block.steps[9]'(by decide +kernel)
theorem s106_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_9 :=
  S8FlexTree.price_substep r job106 _ s106_9 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K8End11PureD2.paid pe)
def s106_10 := job106.block.steps[10]'(by decide +kernel)
theorem s106_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_10 :=
  S8FlexTree.price_substep r job106 _ s106_10 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K8End11PureD2.paid pe)
def s106_11 := job106.block.steps[11]'(by decide +kernel)
theorem s106_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_11 :=
  S8FlexTree.price_substep r job106 _ s106_11 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K8End11PureD2.paid pe)
def s106_12 := job106.block.steps[12]'(by decide +kernel)
theorem s106_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_12 :=
  S8FlexTree.price_substep r job106 _ s106_12 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K12End15PureD2.paid pe)
def s106_13 := job106.block.steps[13]'(by decide +kernel)
theorem s106_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_13 :=
  S8FlexTree.price_substep r job106 _ s106_13 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K12End15PureD2.paid pe)
def s106_14 := job106.block.steps[14]'(by decide +kernel)
theorem s106_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_14 :=
  S8FlexTree.price_substep r job106 _ s106_14 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K12End15PureD2.paid pe)
def s106_15 := job106.block.steps[15]'(by decide +kernel)
theorem s106_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_15 :=
  S8FlexTree.price_substep r job106 _ s106_15 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K12End15PureD2.paid pe)
def s106_16 := job106.block.steps[16]'(by decide +kernel)
theorem s106_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_16 :=
  S8FlexTree.price_substep r job106 _ s106_16 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K16End19PureD2.paid pe)
def s106_17 := job106.block.steps[17]'(by decide +kernel)
theorem s106_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_17 :=
  S8FlexTree.price_substep r job106 _ s106_17 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K16End19PureD2.paid pe)
def s106_18 := job106.block.steps[18]'(by decide +kernel)
theorem s106_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_18 :=
  S8FlexTree.price_substep r job106 _ s106_18 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K16End19PureD2.paid pe)
def s106_19 := job106.block.steps[19]'(by decide +kernel)
theorem s106_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_19 :=
  S8FlexTree.price_substep r job106 _ s106_19 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K16End19PureD2.paid pe)
def s106_20 := job106.block.steps[20]'(by decide +kernel)
theorem s106_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_20 :=
  S8FlexTree.price_substep r job106 _ s106_20 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K20End23PureD2.paid pe)
def s106_21 := job106.block.steps[21]'(by decide +kernel)
theorem s106_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_21 :=
  S8FlexTree.price_substep r job106 _ s106_21 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K20End23PureD2.paid pe)
def s106_22 := job106.block.steps[22]'(by decide +kernel)
theorem s106_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_22 :=
  S8FlexTree.price_substep r job106 _ s106_22 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K20End23PureD2.paid pe)
def s106_23 := job106.block.steps[23]'(by decide +kernel)
theorem s106_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_23 :=
  S8FlexTree.price_substep r job106 _ s106_23 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K20End23PureD2.paid pe)
def s106_24 := job106.block.steps[24]'(by decide +kernel)
theorem s106_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_24 :=
  S8FlexTree.price_substep r job106 _ s106_24 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K24End27PureD2.paid pe)
def s106_25 := job106.block.steps[25]'(by decide +kernel)
theorem s106_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_25 :=
  S8FlexTree.price_substep r job106 _ s106_25 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K24End27PureD2.paid pe)
def s106_26 := job106.block.steps[26]'(by decide +kernel)
theorem s106_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_26 :=
  S8FlexTree.price_substep r job106 _ s106_26 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K24End27PureD2.paid pe)
def s106_27 := job106.block.steps[27]'(by decide +kernel)
theorem s106_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_27 :=
  S8FlexTree.price_substep r job106 _ s106_27 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K24End27PureD2.paid pe)
def s106_28 := job106.block.steps[28]'(by decide +kernel)
theorem s106_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_28 :=
  S8FlexTree.price_substep r job106 _ s106_28 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K28End31PureD2.paid pe)
def s106_29 := job106.block.steps[29]'(by decide +kernel)
theorem s106_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_29 :=
  S8FlexTree.price_substep r job106 _ s106_29 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K28End31PureD2.paid pe)
def s106_30 := job106.block.steps[30]'(by decide +kernel)
theorem s106_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_30 :=
  S8FlexTree.price_substep r job106 _ s106_30 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K28End31PureD2.paid pe)
def s106_31 := job106.block.steps[31]'(by decide +kernel)
theorem s106_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_31 :=
  S8FlexTree.price_substep r job106 _ s106_31 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K28End31PureD2.paid pe)
def s106_32 := job106.block.steps[32]'(by decide +kernel)
theorem s106_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_32 :=
  S8FlexTree.price_substep r job106 _ s106_32 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K32End35PureD2.paid pe)
def s106_33 := job106.block.steps[33]'(by decide +kernel)
theorem s106_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_33 :=
  S8FlexTree.price_substep r job106 _ s106_33 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K32End35PureD2.paid pe)
def s106_34 := job106.block.steps[34]'(by decide +kernel)
theorem s106_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_34 :=
  S8FlexTree.price_substep r job106 _ s106_34 context.adm context.deg (by decide +kernel) (ActualCoupon250J106K32End35PureD2.paid pe)
def s106_35 := job106.block.steps[35]'(by decide +kernel)
theorem s106_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_35 :=
  pointPaid context.row job106 s106_35 ⟨(31/500),(0),(138029260990819933/500000000000000000),(3165),(1)⟩ ⟨(31/500),(61/50),(1982217573466959/100000000000000000),(7018841614801210761/500000000000000000),(6080263848457843/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid106 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job106.block.steps, PrimeHeightJob r job106 s := by
  intro s hs
  change s∈[s106_0,s106_1,s106_2,s106_3,s106_4,s106_5,s106_6,s106_7,s106_8,s106_9,s106_10,s106_11,s106_12,s106_13,s106_14,s106_15,s106_16,s106_17,s106_18,s106_19,s106_20,s106_21,s106_22,s106_23,s106_24,s106_25,s106_26,s106_27,s106_28,s106_29,s106_30,s106_31,s106_32,s106_33,s106_34,s106_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s106_0_paid pe
  · exact s106_1_paid pe
  · exact s106_2_paid pe
  · exact s106_3_paid pe
  · exact s106_4_paid pe
  · exact s106_5_paid pe
  · exact s106_6_paid pe
  · exact s106_7_paid pe
  · exact s106_8_paid pe
  · exact s106_9_paid pe
  · exact s106_10_paid pe
  · exact s106_11_paid pe
  · exact s106_12_paid pe
  · exact s106_13_paid pe
  · exact s106_14_paid pe
  · exact s106_15_paid pe
  · exact s106_16_paid pe
  · exact s106_17_paid pe
  · exact s106_18_paid pe
  · exact s106_19_paid pe
  · exact s106_20_paid pe
  · exact s106_21_paid pe
  · exact s106_22_paid pe
  · exact s106_23_paid pe
  · exact s106_24_paid pe
  · exact s106_25_paid pe
  · exact s106_26_paid pe
  · exact s106_27_paid pe
  · exact s106_28_paid pe
  · exact s106_29_paid pe
  · exact s106_30_paid pe
  · exact s106_31_paid pe
  · exact s106_32_paid pe
  · exact s106_33_paid pe
  · exact s106_34_paid pe
  · exact s106_35_paid pe
#print axioms paid106
def s107_0 := job107.block.steps[0]'(by decide +kernel)
theorem s107_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_0 :=
  S8FlexTree.price_substep r job107 _ s107_0 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K0End3PureD2.paid pe)
def s107_1 := job107.block.steps[1]'(by decide +kernel)
theorem s107_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_1 :=
  S8FlexTree.price_substep r job107 _ s107_1 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K0End3PureD2.paid pe)
def s107_2 := job107.block.steps[2]'(by decide +kernel)
theorem s107_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_2 :=
  S8FlexTree.price_substep r job107 _ s107_2 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K0End3PureD2.paid pe)
def s107_3 := job107.block.steps[3]'(by decide +kernel)
theorem s107_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_3 :=
  S8FlexTree.price_substep r job107 _ s107_3 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K0End3PureD2.paid pe)
def s107_4 := job107.block.steps[4]'(by decide +kernel)
theorem s107_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_4 :=
  S8FlexTree.price_substep r job107 _ s107_4 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K4End7PureD2.paid pe)
def s107_5 := job107.block.steps[5]'(by decide +kernel)
theorem s107_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_5 :=
  S8FlexTree.price_substep r job107 _ s107_5 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K4End7PureD2.paid pe)
def s107_6 := job107.block.steps[6]'(by decide +kernel)
theorem s107_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_6 :=
  S8FlexTree.price_substep r job107 _ s107_6 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K4End7PureD2.paid pe)
def s107_7 := job107.block.steps[7]'(by decide +kernel)
theorem s107_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_7 :=
  S8FlexTree.price_substep r job107 _ s107_7 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K4End7PureD2.paid pe)
def s107_8 := job107.block.steps[8]'(by decide +kernel)
theorem s107_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_8 :=
  S8FlexTree.price_substep r job107 _ s107_8 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K8End11PureD2.paid pe)
def s107_9 := job107.block.steps[9]'(by decide +kernel)
theorem s107_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_9 :=
  S8FlexTree.price_substep r job107 _ s107_9 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K8End11PureD2.paid pe)
def s107_10 := job107.block.steps[10]'(by decide +kernel)
theorem s107_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_10 :=
  S8FlexTree.price_substep r job107 _ s107_10 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K8End11PureD2.paid pe)
def s107_11 := job107.block.steps[11]'(by decide +kernel)
theorem s107_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_11 :=
  S8FlexTree.price_substep r job107 _ s107_11 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K8End11PureD2.paid pe)
def s107_12 := job107.block.steps[12]'(by decide +kernel)
theorem s107_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_12 :=
  pointPaid context.row job107 s107_12 ⟨(31/500),(0),(229341215333694067/500000000000000000),(3165),(1)⟩ ⟨(31/500),(61/50),(13680854510963637/250000000000000000),(7018841614801210761/500000000000000000),(20982359911564511/250000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_13 := job107.block.steps[13]'(by decide +kernel)
theorem s107_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_13 :=
  pointPaid context.row job107 s107_13 ⟨(31/500),(0),(47127483222733123/100000000000000000),(3165),(1)⟩ ⟨(31/500),(61/50),(11553870509140137/200000000000000000),(7018841614801210761/500000000000000000),(3544039872657247/40000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_14 := job107.block.steps[14]'(by decide +kernel)
theorem s107_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_14 :=
  S8FlexTree.price_substep r job107 _ s107_14 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K12End15PureD2.paid pe)
def s107_15 := job107.block.steps[15]'(by decide +kernel)
theorem s107_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_15 :=
  S8FlexTree.price_substep r job107 _ s107_15 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K12End15PureD2.paid pe)
def s107_16 := job107.block.steps[16]'(by decide +kernel)
theorem s107_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_16 :=
  pointPaid context.row job107 s107_16 ⟨(2567/41600),(0),(500000000000000009/1000000000000000000),(3046),(1)⟩ ⟨(2567/41600),(61/50),(2045424335072721/31250000000000000),(2819142549938768813/200000000000000000),(12652032234554401/125000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_17 := job107.block.steps[17]'(by decide +kernel)
theorem s107_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_17 :=
  pointPaid context.row job107 s107_17 ⟨(961/15600),(0),(500000000000000009/1000000000000000000),(3005),(1)⟩ ⟨(961/15600),(61/50),(4100554542030787/62500000000000000),(14116439966654078819/1000000000000000000),(101754374635187403/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_18 := job107.block.steps[18]'(by decide +kernel)
theorem s107_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_18 :=
  S8FlexTree.price_substep r job107 _ s107_18 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K16End19PureD2.paid pe)
def s107_19 := job107.block.steps[19]'(by decide +kernel)
theorem s107_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_19 :=
  S8FlexTree.price_substep r job107 _ s107_19 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K16End19PureD2.paid pe)
def s107_20 := job107.block.steps[20]'(by decide +kernel)
theorem s107_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_20 :=
  pointPaid context.row job107 s107_20 ⟨(2541/41600),(1/16),(566574226533413167/1000000000000000000),(2990),(1)⟩ ⟨(2541/41600),(513/400),(42158910078771443/500000000000000000),(7062969409663455497/500000000000000000),(130918265052464627/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_21 := job107.block.steps[21]'(by decide +kernel)
theorem s107_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_21 :=
  pointPaid context.row job107 s107_21 ⟨(761/12480),(1/8),(642012708343870751/1000000000000000000),(3140),(1)⟩ ⟨(761/12480),(269/200),(53676837121435141/500000000000000000),(7026341688315142703/500000000000000000),(164929871584304807/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_22 := job107.block.steps[22]'(by decide +kernel)
theorem s107_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_22 :=
  S8FlexTree.price_substep r job107 _ s107_22 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K20End23PureD2.paid pe)
def s107_23 := job107.block.steps[23]'(by decide +kernel)
theorem s107_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_23 :=
  S8FlexTree.price_substep r job107 _ s107_23 context.adm context.deg (by decide +kernel) (ActualCoupon250J107K20End23PureD2.paid pe)
def s107_24 := job107.block.steps[24]'(by decide +kernel)
theorem s107_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_24 :=
  pointPaid context.row job107 s107_24 ⟨(503/8320),(3/16),(727495707309100677/1000000000000000000),(3124),(1)⟩ ⟨(503/8320),(563/400),(68982156268787749/500000000000000000),(3515524147935215129/250000000000000000),(21219600914220277/100000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_25 := job107.block.steps[25]'(by decide +kernel)
theorem s107_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_25 :=
  pointPaid context.row job107 s107_25 ⟨(1883/31200),(3/16),(727495707309100677/1000000000000000000),(3081),(1)⟩ ⟨(1883/31200),(563/400),(69145855141076471/500000000000000000),(14082724991647889227/1000000000000000000),(53330640854361763/250000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_26 := job107.block.steps[26]'(by decide +kernel)
theorem s107_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_26 :=
  pointPaid context.row job107 s107_26 ⟨(1251/20800),(3/16),(727495707309100677/1000000000000000000),(2999),(1)⟩ ⟨(1251/20800),(563/400),(138942872479437837/1000000000000000000),(564966555631005149/40000000000000000),(53896790656035689/250000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_27 := job107.block.steps[27]'(by decide +kernel)
theorem s107_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_27 :=
  pointPaid context.row job107 s107_27 ⟨(187/3120),(1/4),(412180317675032041/500000000000000000),(3107),(1)⟩ ⟨(187/3120),(147/100),(5541076605745981/31250000000000000),(14071522426222522107/1000000000000000000),(136512652245152299/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_28 := job107.block.steps[28]'(by decide +kernel)
theorem s107_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_28 :=
  pointPaid context.row job107 s107_28 ⟨(2489/41600),(1/4),(412180317675032041/500000000000000000),(3065),(1)⟩ ⟨(2489/41600),(147/100),(88864797795697979/500000000000000000),(14092178510174631839/1000000000000000000),(68616638654209989/250000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_29 := job107.block.steps[29]'(by decide +kernel)
theorem s107_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_29 :=
  pointPaid context.row job107 s107_29 ⟨(3727/62400),(1/4),(412180317675032041/500000000000000000),(3024),(1)⟩ ⟨(3727/62400),(147/100),(178146317412147463/1000000000000000000),(14112895326866466381/1000000000000000000),(275917534030656911/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_30 := job107.block.steps[30]'(by decide +kernel)
theorem s107_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_30 :=
  pointPaid context.row job107 s107_30 ⟨(619/10400),(5/16),(233530744679027803/250000000000000000),(3133),(1)⟩ ⟨(619/10400),(613/400),(227353648181817407/1000000000000000000),(14060337669526709107/1000000000000000000),(6988911081053809/20000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_31 := job107.block.steps[31]'(by decide +kernel)
theorem s107_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_31 :=
  pointPaid context.row job107 s107_31 ⟨(3701/62400),(5/16),(233530744679027803/250000000000000000),(3050),(1)⟩ ⟨(3701/62400),(613/400),(228403360386109339/1000000000000000000),(7050822364616345509/500000000000000000),(353119315894382271/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_32 := job107.block.steps[32]'(by decide +kernel)
theorem s107_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_32 :=
  pointPaid context.row job107 s107_32 ⟨(2463/41600),(5/16),(233530744679027803/250000000000000000),(3009),(1)⟩ ⟨(2463/41600),(613/400),(228943915658599217/1000000000000000000),(2824477881641588769/200000000000000000),(177497232692879687/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_33 := job107.block.steps[33]'(by decide +kernel)
theorem s107_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_33 :=
  pointPaid context.row job107 s107_33 ⟨(461/7800),(3/8),(1058500008306337343/1000000000000000000),(3160),(1)⟩ ⟨(461/7800),(319/200),(291505111012698049/1000000000000000000),(1756146334891043051/125000000000000000),(27952670777049017/62500000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_34 := job107.block.steps[34]'(by decide +kernel)
theorem s107_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_34 :=
  pointPaid context.row job107 s107_34 ⟨(49/832),(3/8),(1058500008306337343/1000000000000000000),(3075),(1)⟩ ⟨(49/832),(319/200),(292861852008707023/1000000000000000000),(2818082410988131751/200000000000000000),(225979495430010007/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s107_35 := job107.block.steps[35]'(by decide +kernel)
theorem s107_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_35 :=
  pointPaid context.row job107 s107_35 ⟨(4719269166666666666666675551/80207573333333333333333472000),(3/8),(1058500008306337343/1000000000000000000),(3053),(1)⟩ ⟨(4719269166666666666666675551/80207573333333333333333472000),(319/200),(146612843580589723/500000000000000000),(14101545362319590439/1000000000000000000),(113308480120740159/250000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid107 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job107.block.steps, PrimeHeightJob r job107 s := by
  intro s hs
  change s∈[s107_0,s107_1,s107_2,s107_3,s107_4,s107_5,s107_6,s107_7,s107_8,s107_9,s107_10,s107_11,s107_12,s107_13,s107_14,s107_15,s107_16,s107_17,s107_18,s107_19,s107_20,s107_21,s107_22,s107_23,s107_24,s107_25,s107_26,s107_27,s107_28,s107_29,s107_30,s107_31,s107_32,s107_33,s107_34,s107_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s107_0_paid pe
  · exact s107_1_paid pe
  · exact s107_2_paid pe
  · exact s107_3_paid pe
  · exact s107_4_paid pe
  · exact s107_5_paid pe
  · exact s107_6_paid pe
  · exact s107_7_paid pe
  · exact s107_8_paid pe
  · exact s107_9_paid pe
  · exact s107_10_paid pe
  · exact s107_11_paid pe
  · exact s107_12_paid pe
  · exact s107_13_paid pe
  · exact s107_14_paid pe
  · exact s107_15_paid pe
  · exact s107_16_paid pe
  · exact s107_17_paid pe
  · exact s107_18_paid pe
  · exact s107_19_paid pe
  · exact s107_20_paid pe
  · exact s107_21_paid pe
  · exact s107_22_paid pe
  · exact s107_23_paid pe
  · exact s107_24_paid pe
  · exact s107_25_paid pe
  · exact s107_26_paid pe
  · exact s107_27_paid pe
  · exact s107_28_paid pe
  · exact s107_29_paid pe
  · exact s107_30_paid pe
  · exact s107_31_paid pe
  · exact s107_32_paid pe
  · exact s107_33_paid pe
  · exact s107_34_paid pe
  · exact s107_35_paid pe
#print axioms paid107
def s108_0 := job108.block.steps[0]'(by decide +kernel)
theorem s108_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_0 :=
  pointPaid context.row job108 s108_0 ⟨(1831/31200),(3/8),(1058500008306337343/1000000000000000000),(2993),(1)⟩ ⟨(1831/31200),(319/200),(18390374176355451/62500000000000000),(14131896271938427959/1000000000000000000),(456765533652544481/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s108_1 := job108.block.steps[1]'(by decide +kernel)
theorem s108_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_1 := ClosedCusp.Dyadic250.Wheel.B108S1.paid

def s108_2 := job108.block.steps[2]'(by decide +kernel)
theorem s108_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_2 := ClosedCusp.Dyadic250.Wheel.B108S2.paid

def s108_3 := job108.block.steps[3]'(by decide +kernel)
theorem s108_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_3 := ClosedCusp.Dyadic250.Wheel.B108S3.paid

def s108_4 := job108.block.steps[4]'(by decide +kernel)
theorem s108_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_4 := ClosedCusp.Dyadic250.Wheel.B108S4.paid

def s108_5 := job108.block.steps[5]'(by decide +kernel)
theorem s108_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_5 := ClosedCusp.Dyadic250.Wheel.B108S5.paid

def s108_6 := job108.block.steps[6]'(by decide +kernel)
theorem s108_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_6 := ClosedCusp.Dyadic250.Wheel.B108S6.paid

def s108_7 := job108.block.steps[7]'(by decide +kernel)
theorem s108_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_7 := ClosedCusp.Dyadic250.Wheel.B108S7.paid

def s108_8 := job108.block.steps[8]'(by decide +kernel)
theorem s108_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_8 := ClosedCusp.Dyadic250.Wheel.B108S8.paid

def s108_9 := job108.block.steps[9]'(by decide +kernel)
theorem s108_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_9 := ClosedCusp.Dyadic250.Wheel.B108S9.paid

def s108_10 := job108.block.steps[10]'(by decide +kernel)
theorem s108_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_10 := ClosedCusp.Dyadic250.Wheel.B108S10.paid

def s108_11 := job108.block.steps[11]'(by decide +kernel)
theorem s108_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_11 := ClosedCusp.Dyadic250.Wheel.B108S11.paid

def s108_12 := job108.block.steps[12]'(by decide +kernel)
theorem s108_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_12 := ClosedCusp.Dyadic250.Wheel.B108S12.paid

def s108_13 := job108.block.steps[13]'(by decide +kernel)
theorem s108_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_13 := ClosedCusp.Dyadic250.Wheel.B108S13.paid

def s108_14 := job108.block.steps[14]'(by decide +kernel)
theorem s108_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_14 := ClosedCusp.Dyadic250.Wheel.B108S14.paid

def s108_15 := job108.block.steps[15]'(by decide +kernel)
theorem s108_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_15 := ClosedCusp.Dyadic250.Wheel.B108S15.paid

def s108_16 := job108.block.steps[16]'(by decide +kernel)
theorem s108_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_16 := ClosedCusp.Dyadic250.Wheel.B108S16.paid

def s108_17 := job108.block.steps[17]'(by decide +kernel)
theorem s108_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_17 := ClosedCusp.Dyadic250.Wheel.B108S17.paid

def s108_18 := job108.block.steps[18]'(by decide +kernel)
theorem s108_18_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_18 := ClosedCusp.Dyadic250.Wheel.B108S18.paid

def s108_19 := job108.block.steps[19]'(by decide +kernel)
theorem s108_19_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_19 := ClosedCusp.Dyadic250.Wheel.B108S19.paid

def s108_20 := job108.block.steps[20]'(by decide +kernel)
theorem s108_20_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_20 := ClosedCusp.Dyadic250.Wheel.B108S20.paid

def s108_21 := job108.block.steps[21]'(by decide +kernel)
theorem s108_21_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_21 := ClosedCusp.Dyadic250.Wheel.B108S21.paid

def s108_22 := job108.block.steps[22]'(by decide +kernel)
theorem s108_22_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_22 := ClosedCusp.Dyadic250.Wheel.B108S22.paid

def s108_23 := job108.block.steps[23]'(by decide +kernel)
theorem s108_23_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_23 := ClosedCusp.Dyadic250.Wheel.B108S23.paid

def s108_24 := job108.block.steps[24]'(by decide +kernel)
theorem s108_24_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_24 := ClosedCusp.Dyadic250.Wheel.B108S24.paid

def s108_25 := job108.block.steps[25]'(by decide +kernel)
theorem s108_25_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_25 := ClosedCusp.Dyadic250.Wheel.B108S25.paid

def s108_26 := job108.block.steps[26]'(by decide +kernel)
theorem s108_26_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_26 := ClosedCusp.Dyadic250.Wheel.B108S26.paid

def s108_27 := job108.block.steps[27]'(by decide +kernel)
theorem s108_27_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_27 := ClosedCusp.Dyadic250.Wheel.B108S27.paid

def s108_28 := job108.block.steps[28]'(by decide +kernel)
theorem s108_28_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_28 := ClosedCusp.Dyadic250.Wheel.B108S28.paid

def s108_29 := job108.block.steps[29]'(by decide +kernel)
theorem s108_29_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_29 := ClosedCusp.Dyadic250.Wheel.B108S29.paid

def s108_30 := job108.block.steps[30]'(by decide +kernel)
theorem s108_30_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_30 := ClosedCusp.Dyadic250.Wheel.B108S30.paid

def s108_31 := job108.block.steps[31]'(by decide +kernel)
theorem s108_31_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_31 := ClosedCusp.Dyadic250.Wheel.B108S31.paid

def s108_32 := job108.block.steps[32]'(by decide +kernel)
theorem s108_32_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_32 := ClosedCusp.Dyadic250.Wheel.B108S32.paid

def s108_33 := job108.block.steps[33]'(by decide +kernel)
theorem s108_33_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_33 := ClosedCusp.Dyadic250.Wheel.B108S33.paid

def s108_34 := job108.block.steps[34]'(by decide +kernel)
theorem s108_34_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_34 := ClosedCusp.Dyadic250.Wheel.B108S34.paid

def s108_35 := job108.block.steps[35]'(by decide +kernel)
theorem s108_35_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_35 := ClosedCusp.Dyadic250.Wheel.B108S35.paid

theorem paid108 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job108.block.steps, PrimeHeightJob r job108 s := by
  intro s hs
  change s∈[s108_0,s108_1,s108_2,s108_3,s108_4,s108_5,s108_6,s108_7,s108_8,s108_9,s108_10,s108_11,s108_12,s108_13,s108_14,s108_15,s108_16,s108_17,s108_18,s108_19,s108_20,s108_21,s108_22,s108_23,s108_24,s108_25,s108_26,s108_27,s108_28,s108_29,s108_30,s108_31,s108_32,s108_33,s108_34,s108_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s108_0_paid pe
  · exact s108_1_paid pe
  · exact s108_2_paid pe
  · exact s108_3_paid pe
  · exact s108_4_paid pe
  · exact s108_5_paid pe
  · exact s108_6_paid pe
  · exact s108_7_paid pe
  · exact s108_8_paid pe
  · exact s108_9_paid pe
  · exact s108_10_paid pe
  · exact s108_11_paid pe
  · exact s108_12_paid pe
  · exact s108_13_paid pe
  · exact s108_14_paid pe
  · exact s108_15_paid pe
  · exact s108_16_paid pe
  · exact s108_17_paid pe
  · exact s108_18_paid pe
  · exact s108_19_paid pe
  · exact s108_20_paid pe
  · exact s108_21_paid pe
  · exact s108_22_paid pe
  · exact s108_23_paid pe
  · exact s108_24_paid pe
  · exact s108_25_paid pe
  · exact s108_26_paid pe
  · exact s108_27_paid pe
  · exact s108_28_paid pe
  · exact s108_29_paid pe
  · exact s108_30_paid pe
  · exact s108_31_paid pe
  · exact s108_32_paid pe
  · exact s108_33_paid pe
  · exact s108_34_paid pe
  · exact s108_35_paid pe
#print axioms paid108
def s109_0 := job109.block.steps[0]'(by decide +kernel)
theorem s109_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_0 := ClosedCusp.Dyadic250.Wheel.B109S0.paid

def s109_1 := job109.block.steps[1]'(by decide +kernel)
theorem s109_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_1 := ClosedCusp.Dyadic250.Wheel.B109S1.paid

def s109_2 := job109.block.steps[2]'(by decide +kernel)
theorem s109_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_2 := ClosedCusp.Dyadic250.Wheel.B109S2.paid

def s109_3 := job109.block.steps[3]'(by decide +kernel)
theorem s109_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_3 := ClosedCusp.Dyadic250.Wheel.B109S3.paid

def s109_4 := job109.block.steps[4]'(by decide +kernel)
theorem s109_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_4 := ClosedCusp.Dyadic250.Wheel.B109S4.paid

def s109_5 := job109.block.steps[5]'(by decide +kernel)
theorem s109_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_5 := ClosedCusp.Dyadic250.Wheel.B109S5.paid

def s109_6 := job109.block.steps[6]'(by decide +kernel)
theorem s109_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_6 := ClosedCusp.Dyadic250.Wheel.B109S6.paid

def s109_7 := job109.block.steps[7]'(by decide +kernel)
theorem s109_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_7 := ClosedCusp.Dyadic250.Wheel.B109S7.paid

def s109_8 := job109.block.steps[8]'(by decide +kernel)
theorem s109_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_8 := ClosedCusp.Dyadic250.Wheel.B109S8.paid

def s109_9 := job109.block.steps[9]'(by decide +kernel)
theorem s109_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_9 := ClosedCusp.Dyadic250.Wheel.B109S9.paid

def s109_10 := job109.block.steps[10]'(by decide +kernel)
theorem s109_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_10 := ClosedCusp.Dyadic250.Wheel.B109S10.paid

def s109_11 := job109.block.steps[11]'(by decide +kernel)
theorem s109_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_11 := ClosedCusp.Dyadic250.Wheel.B109S11.paid

def s109_12 := job109.block.steps[12]'(by decide +kernel)
theorem s109_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_12 := ClosedCusp.Dyadic250.Wheel.B109S12.paid

def s109_13 := job109.block.steps[13]'(by decide +kernel)
theorem s109_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_13 := ClosedCusp.Dyadic250.Wheel.B109S13.paid

def s109_14 := job109.block.steps[14]'(by decide +kernel)
theorem s109_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_14 := ClosedCusp.Dyadic250.Wheel.B109S14.paid

def s109_15 := job109.block.steps[15]'(by decide +kernel)
theorem s109_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_15 := ClosedCusp.Dyadic250.Wheel.B109S15.paid

def s109_16 := job109.block.steps[16]'(by decide +kernel)
theorem s109_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_16 := ClosedCusp.Dyadic250.Wheel.B109S16.paid

def s109_17 := job109.block.steps[17]'(by decide +kernel)
theorem s109_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_17 := ClosedCusp.Dyadic250.Wheel.B109S17.paid

theorem paid109 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job109.block.steps, PrimeHeightJob r job109 s := by
  intro s hs
  change s∈[s109_0,s109_1,s109_2,s109_3,s109_4,s109_5,s109_6,s109_7,s109_8,s109_9,s109_10,s109_11,s109_12,s109_13,s109_14,s109_15,s109_16,s109_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s109_0_paid pe
  · exact s109_1_paid pe
  · exact s109_2_paid pe
  · exact s109_3_paid pe
  · exact s109_4_paid pe
  · exact s109_5_paid pe
  · exact s109_6_paid pe
  · exact s109_7_paid pe
  · exact s109_8_paid pe
  · exact s109_9_paid pe
  · exact s109_10_paid pe
  · exact s109_11_paid pe
  · exact s109_12_paid pe
  · exact s109_13_paid pe
  · exact s109_14_paid pe
  · exact s109_15_paid pe
  · exact s109_16_paid pe
  · exact s109_17_paid pe
#print axioms paid109
end
end ClosedCusp.Dyadic250.Exec
