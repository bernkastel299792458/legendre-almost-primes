import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices007
import S8.RealRows.Dyadic250Prices008
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s32_0 := job32.block.steps[0]'(by decide +kernel)
/-- plan block 32 (absolute), plan cells all; engine pair fee 0.0742900823, Lean charge ≤ 0.0742900823. -/
def b032_1 : PairBlock :=
  ⟨.square (7077189166666666666666678919/20051893333333333333333368000) (33588938092745661/100000000000000000) (423391993158321001/500000000000000000) (100031602664659041/100000000000000000),
   ⟨(25428948783/100000000000), (255651087313/1000000000000), (500000000000002199/500000000000000000), (21/50), (112899/500000), (166415530065520563/125000000000000000), (28156644826479/500000000000000000), 4, 5599732809823, (20419633750090551/125000000000000000), 20, [((53113/200000), (43386297908872073/1000000000000000000)), ((288117/1000000), (12489331373714989/100000000000000000)), ((77667/250000), (801005935808633/4000000000000000))]⟩,
   (489502625833333333333334176427/1924981760000000000000003328000), 700, (74290082312941857/1000000000000000000)⟩

theorem b032_1_check : b032_1.check r 254 = true := by decide +kernel

def b032_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3278351837126645290553/10000000000000000000000), (21/50), (50000000000000219898479357483/50000000000000000000000000000), (332999316209431698715191168813/250000000000000000000000000000), (227930189433761602943729/1000000000000000000000000000000)⟩
theorem b032_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((33588938092745661/100000000000000000):ℚ):ℝ)*ℓ + (((423391993158321001/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7077189166666666666666678919/20051893333333333333333368000):ℚ)*ℓ)) (Real.exp (((489502625833333333333334176427/1924981760000000000000003328000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (130) b032_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (130) b032_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((33588938092745661/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (130) b032_1_w := by decide +kernel
  have ed : ((423391993158321001/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (130) b032_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s32_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_0 :=
  LocalHeight.absolute pe context job32 s32_0 b032_1 (7077189166666666666666678919/20051893333333333333333368000) (100031602664659041/100000000000000000) ⟨(33588938092745661/100000000000000000),(423391993158321001/500000000000000000),(39116398124386479/1000000000000000000),(2921409478679936983/1000000000000000000),(325944637623749/125000000000000000)⟩ ⟨(7077189166666666666666678919/20051893333333333333333368000),0,(211784567568709467/500000000000000000),(1000000),(6)⟩
    b032_1_check rfl (b032_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s32_1 := job32.block.steps[1]'(by decide +kernel)
theorem s32_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_1 :=
  S8FlexTree.price_substep r job32 _ s32_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ32K0End3D2.paid pe)
def s32_2 := job32.block.steps[2]'(by decide +kernel)
theorem s32_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_2 :=
  S8FlexTree.price_substep r job32 _ s32_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ32K0End3D2.paid pe)
def s32_3 := job32.block.steps[3]'(by decide +kernel)
theorem s32_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_3 :=
  S8FlexTree.price_substep r job32 _ s32_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ32K0End3D2.paid pe)
def s32_4 := job32.block.steps[4]'(by decide +kernel)
theorem s32_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_4 :=
  S8FlexTree.price_substep r job32 _ s32_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ32K4End5D2.paid pe)
def s32_5 := job32.block.steps[5]'(by decide +kernel)
theorem s32_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_5 :=
  LocalHeight.absolute pe context job32 s32_5 b032_1 (7077189166666666666666678919/20051893333333333333333368000) (100031602664659041/100000000000000000) ⟨(33588938092745661/100000000000000000),(423391993158321001/500000000000000000),(27253372884676443/500000000000000000),(2921409478679936983/1000000000000000000),(3633500495898779/1000000000000000000)⟩ ⟨(7077189166666666666666678919/20051893333333333333333368000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b032_1_check rfl (b032_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid32 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job32.block.steps, PrimeHeightJob r job32 s := by
  intro s hs
  change s∈[s32_0,s32_1,s32_2,s32_3,s32_4,s32_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s32_0_paid pe
  · exact s32_1_paid pe
  · exact s32_2_paid pe
  · exact s32_3_paid pe
  · exact s32_4_paid pe
  · exact s32_5_paid pe
#print axioms paid32
def s33_0 := job33.block.steps[0]'(by decide +kernel)
theorem s33_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_0 :=
  S8FlexTree.price_substep r job33 _ s33_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ33K0End3D2.paid pe)
def s33_1 := job33.block.steps[1]'(by decide +kernel)
theorem s33_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_1 :=
  S8FlexTree.price_substep r job33 _ s33_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ33K0End3D2.paid pe)
def s33_2 := job33.block.steps[2]'(by decide +kernel)
theorem s33_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_2 :=
  S8FlexTree.price_substep r job33 _ s33_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ33K0End3D2.paid pe)
def s33_3 := job33.block.steps[3]'(by decide +kernel)
theorem s33_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_3 :=
  S8FlexTree.price_substep r job33 _ s33_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ33K0End3D2.paid pe)
def s33_4 := job33.block.steps[4]'(by decide +kernel)
theorem s33_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_4 :=
  S8FlexTree.price_substep r job33 _ s33_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ33K4End4D2.paid pe)
theorem paid33 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job33.block.steps, PrimeHeightJob r job33 s := by
  intro s hs
  change s∈[s33_0,s33_1,s33_2,s33_3,s33_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s33_0_paid pe
  · exact s33_1_paid pe
  · exact s33_2_paid pe
  · exact s33_3_paid pe
  · exact s33_4_paid pe
#print axioms paid33
def s34_0 := job34.block.steps[0]'(by decide +kernel)
/-- plan block 34 (absolute), plan cells all; engine pair fee 0.0689284918, Lean charge ≤ 0.0689284918. -/
def b034_2 : PairBlock :=
  ⟨.square (676789105833333333333334505099/1924981760000000000000003328000) (335993507704112631/1000000000000000000) (13566720823241231/15625000000000000) (100031602664659041/100000000000000000),
   ⟨(257012686793/1000000000000), (64593571569/250000000000), (1000000000000003087/1000000000000000000), (21/50), (8923/40000), (1300038679847421/976562500000000), (247523384193/3906250000000000), 4, 3930351586413, (10209816875508687/62500000000000000), 20, [((33451/125000), (40397774543317001/1000000000000000000)), ((288797/1000000), (116598570522966143/1000000000000000000)), ((309987/1000000), (187404912485887061/1000000000000000000))]⟩,
   (494744734166666666666667518677/1924981760000000000000003328000), 700, (13785698356903763/200000000000000000)⟩

theorem b034_2_check : b034_2.check r 254 = true := by decide +kernel

def b034_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3133177705770783877141/10000000000000000000000), (21/50), (62500000000000192923486724399/62500000000000000000000000000), (41624909331247165224210425433/31250000000000000000000000000), (30222917611591929858189/125000000000000000000000000000)⟩
theorem b034_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335993507704112631/1000000000000000000):ℚ):ℝ)*ℓ + (((13566720823241231/15625000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((676789105833333333333334505099/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((494744734166666666666667518677/1924981760000000000000003328000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (130) b034_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (130) b034_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335993507704112631/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (130) b034_2_w := by decide +kernel
  have ed : ((13566720823241231/15625000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (130) b034_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s34_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_0 :=
  LocalHeight.absolute pe context job34 s34_0 b034_2 (676789105833333333333334505099/1924981760000000000000003328000) (100031602664659041/100000000000000000) ⟨(335993507704112631/1000000000000000000),(13566720823241231/15625000000000000),(38965502548026489/1000000000000000000),(1459567097346070883/500000000000000000),(2593415542674807/1000000000000000000)⟩ ⟨(676789105833333333333334505099/1924981760000000000000003328000),0,(422751364708261083/1000000000000000000),(1000000),(6)⟩
    b034_2_check rfl (b034_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s34_1 := job34.block.steps[1]'(by decide +kernel)
theorem s34_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_1 :=
  S8FlexTree.price_substep r job34 _ s34_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ34K0End3D2.paid pe)
def s34_2 := job34.block.steps[2]'(by decide +kernel)
theorem s34_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_2 :=
  S8FlexTree.price_substep r job34 _ s34_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ34K0End3D2.paid pe)
def s34_3 := job34.block.steps[3]'(by decide +kernel)
theorem s34_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_3 :=
  S8FlexTree.price_substep r job34 _ s34_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ34K0End3D2.paid pe)
def s34_4 := job34.block.steps[4]'(by decide +kernel)
theorem s34_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_4 :=
  S8FlexTree.price_substep r job34 _ s34_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ34K4End5D2.paid pe)
def s34_5 := job34.block.steps[5]'(by decide +kernel)
theorem s34_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_5 :=
  LocalHeight.absolute pe context job34 s34_5 b034_2 (676789105833333333333334505099/1924981760000000000000003328000) (100031602664659041/100000000000000000) ⟨(335993507704112631/1000000000000000000),(13566720823241231/15625000000000000),(27253372884676443/500000000000000000),(1459567097346070883/500000000000000000),(226736844797257/62500000000000000)⟩ ⟨(676789105833333333333334505099/1924981760000000000000003328000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b034_2_check rfl (b034_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid34 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job34.block.steps, PrimeHeightJob r job34 s := by
  intro s hs
  change s∈[s34_0,s34_1,s34_2,s34_3,s34_4,s34_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s34_0_paid pe
  · exact s34_1_paid pe
  · exact s34_2_paid pe
  · exact s34_3_paid pe
  · exact s34_4_paid pe
  · exact s34_5_paid pe
#print axioms paid34
def s35_0 := job35.block.steps[0]'(by decide +kernel)
theorem s35_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_0 :=
  S8FlexTree.price_substep r job35 _ s35_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ35K0End3D2.paid pe)
def s35_1 := job35.block.steps[1]'(by decide +kernel)
theorem s35_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_1 :=
  S8FlexTree.price_substep r job35 _ s35_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ35K0End3D2.paid pe)
def s35_2 := job35.block.steps[2]'(by decide +kernel)
theorem s35_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_2 :=
  S8FlexTree.price_substep r job35 _ s35_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ35K0End3D2.paid pe)
def s35_3 := job35.block.steps[3]'(by decide +kernel)
theorem s35_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_3 :=
  S8FlexTree.price_substep r job35 _ s35_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ35K0End3D2.paid pe)
def s35_4 := job35.block.steps[4]'(by decide +kernel)
theorem s35_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_4 :=
  S8FlexTree.price_substep r job35 _ s35_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ35K4End4D2.paid pe)
theorem paid35 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job35.block.steps, PrimeHeightJob r job35 s := by
  intro s hs
  change s∈[s35_0,s35_1,s35_2,s35_3,s35_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s35_0_paid pe
  · exact s35_1_paid pe
  · exact s35_2_paid pe
  · exact s35_3_paid pe
  · exact s35_4_paid pe
#print axioms paid35
end
end ClosedCusp.Dyadic250.Exec
