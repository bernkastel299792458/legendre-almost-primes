import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices008
import S8.RealRows.Dyadic250Prices009
import S8.RealRows.ActualCoupon250J39K4End4MixedD2
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s36_0 := job36.block.steps[0]'(by decide +kernel)
theorem s36_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job36 s36_0 :=
  S8FlexTree.price_substep r job36 _ s36_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ36K0End3D2.paid pe)
def s36_1 := job36.block.steps[1]'(by decide +kernel)
theorem s36_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job36 s36_1 :=
  S8FlexTree.price_substep r job36 _ s36_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ36K0End3D2.paid pe)
def s36_2 := job36.block.steps[2]'(by decide +kernel)
theorem s36_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job36 s36_2 :=
  S8FlexTree.price_substep r job36 _ s36_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ36K0End3D2.paid pe)
def s36_3 := job36.block.steps[3]'(by decide +kernel)
theorem s36_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job36 s36_3 :=
  S8FlexTree.price_substep r job36 _ s36_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ36K0End3D2.paid pe)
def s36_4 := job36.block.steps[4]'(by decide +kernel)
theorem s36_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job36 s36_4 :=
  S8FlexTree.price_substep r job36 _ s36_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ36K4End4D2.paid pe)
theorem paid36 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job36.block.steps, PrimeHeightJob r job36 s := by
  intro s hs
  change s∈[s36_0,s36_1,s36_2,s36_3,s36_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s36_0_paid pe
  · exact s36_1_paid pe
  · exact s36_2_paid pe
  · exact s36_3_paid pe
  · exact s36_4_paid pe
#print axioms paid36
def s37_0 := job37.block.steps[0]'(by decide +kernel)
theorem s37_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job37 s37_0 :=
  S8FlexTree.price_substep r job37 _ s37_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ37K0End3D2.paid pe)
def s37_1 := job37.block.steps[1]'(by decide +kernel)
theorem s37_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job37 s37_1 :=
  S8FlexTree.price_substep r job37 _ s37_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ37K0End3D2.paid pe)
def s37_2 := job37.block.steps[2]'(by decide +kernel)
theorem s37_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job37 s37_2 :=
  S8FlexTree.price_substep r job37 _ s37_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ37K0End3D2.paid pe)
def s37_3 := job37.block.steps[3]'(by decide +kernel)
theorem s37_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job37 s37_3 :=
  S8FlexTree.price_substep r job37 _ s37_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ37K0End3D2.paid pe)
def s37_4 := job37.block.steps[4]'(by decide +kernel)
theorem s37_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job37 s37_4 :=
  S8FlexTree.price_substep r job37 _ s37_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ37K4End4D2.paid pe)
theorem paid37 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job37.block.steps, PrimeHeightJob r job37 s := by
  intro s hs
  change s∈[s37_0,s37_1,s37_2,s37_3,s37_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s37_0_paid pe
  · exact s37_1_paid pe
  · exact s37_2_paid pe
  · exact s37_3_paid pe
  · exact s37_4_paid pe
#print axioms paid37
def s38_0 := job38.block.steps[0]'(by decide +kernel)
/-- plan block 38 (absolute), plan cells all; engine pair fee 0.0631553552, Lean charge ≤ 0.0631553552. -/
def b038_0 : PairBlock :=
  ⟨.square (8336405993827160493827174929/23765206913580246913580288000) (337352711385300269/1000000000000000000) (451339134186662167/500000000000000000) (100031602664659041/100000000000000000),
   ⟨(3280738559/12500000000), (263820684203/1000000000000), (1000000000000001521/1000000000000000000), (21/50), (217629/1000000), (332759304452465121/250000000000000000), (80231849178293/1000000000000000000), 4, 1936241812240, (163357070033753617/1000000000000000000), 20, [((67923/250000), (34573869609134751/1000000000000000000)), ((290159/1000000), (50166923222293721/500000000000000000)), ((154313/500000), (32406997137719479/200000000000000000))]⟩,
   (505228950833333333333334203177/1924981760000000000000003328000), 700, (31577677618955339/500000000000000000)⟩

theorem b038_0_check : b038_0.check r 254 = true := by decide +kernel

def b038_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (725174119124570664249/2500000000000000000000), (21/50), (250000000000000380146345798487/250000000000000000000000000000), (166499624529801664586621631303/125000000000000000000000000000), (125156732778471126122899/500000000000000000000000000000)⟩
theorem b038_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((337352711385300269/1000000000000000000):ℚ):ℝ)*ℓ + (((451339134186662167/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((8336405993827160493827174929/23765206913580246913580288000):ℚ)*ℓ)) (Real.exp (((505228950833333333333334203177/1924981760000000000000003328000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (8336405993827160493827174929/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (8336405993827160493827174929/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((337352711385300269/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (8336405993827160493827174929/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_0_w := by decide +kernel
  have ed : ((451339134186662167/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (8336405993827160493827174929/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s38_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job38 s38_0 :=
  LocalHeight.absolute pe context job38 s38_0 b038_0 (8336405993827160493827174929/23765206913580246913580288000) (100031602664659041/100000000000000000) ⟨(337352711385300269/1000000000000000000),(451339134186662167/500000000000000000),(106213639284414359/1000000000000000000),(2905397009752706257/1000000000000000000),(3501351490759871/500000000000000000)⟩ ⟨(8336405993827160493827174929/23765206913580246913580288000),0,(348983606539362303/500000000000000000),(1000000),(6)⟩
    b038_0_check rfl (b038_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s38_1 := job38.block.steps[1]'(by decide +kernel)
theorem s38_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job38 s38_1 :=
  S8FlexTree.price_substep r job38 _ s38_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ38K0End3D2.paid pe)
def s38_2 := job38.block.steps[2]'(by decide +kernel)
theorem s38_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job38 s38_2 :=
  S8FlexTree.price_substep r job38 _ s38_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ38K0End3D2.paid pe)
def s38_3 := job38.block.steps[3]'(by decide +kernel)
theorem s38_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job38 s38_3 :=
  S8FlexTree.price_substep r job38 _ s38_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ38K0End3D2.paid pe)
def s38_4 := job38.block.steps[4]'(by decide +kernel)
theorem s38_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job38 s38_4 :=
  S8FlexTree.price_substep r job38 _ s38_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ38K4End5D2.paid pe)
def s38_5 := job38.block.steps[5]'(by decide +kernel)
/-- plan block 38 (absolute), plan cells all; engine pair fee 0.0589843669, Lean charge ≤ 0.0589843669. -/
def b038_1 : PairBlock :=
  ⟨.square (8290703672839506172839520529/23765206913580246913580288000) (335982199981554469/1000000000000000000) (910814070277659817/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(3280738559/12500000000), (263820684203/1000000000000), (1000000000000001521/1000000000000000000), (21/50), (217629/1000000), (332759304452465121/250000000000000000), (80231849178293/1000000000000000000), 4, 1936241812240, (163357070033753617/1000000000000000000), 20, [((67923/250000), (34573869609134751/1000000000000000000)), ((290159/1000000), (50166923222293721/500000000000000000)), ((154313/500000), (32406997137719479/200000000000000000))]⟩,
   (505228950833333333333334203177/1924981760000000000000003328000), 700, (58984366900387583/1000000000000000000)⟩

theorem b038_1_check : b038_1.check r 254 = true := by decide +kernel

def b038_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1422861539116096901229/5000000000000000000000), (21/50), (250000000000000380146345798487/250000000000000000000000000000), (332999183799841909400462788323/250000000000000000000000000000), (272066719363533179070559/1000000000000000000000000000000)⟩
theorem b038_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335982199981554469/1000000000000000000):ℚ):ℝ)*ℓ + (((910814070277659817/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((8290703672839506172839520529/23765206913580246913580288000):ℚ)*ℓ)) (Real.exp (((505228950833333333333334203177/1924981760000000000000003328000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (8290703672839506172839520529/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (8290703672839506172839520529/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335982199981554469/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (8290703672839506172839520529/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_1_w := by decide +kernel
  have ed : ((910814070277659817/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (8290703672839506172839520529/23765206913580246913580288000) (505228950833333333333334203177/1924981760000000000000003328000) (130) b038_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s38_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job38 s38_5 :=
  LocalHeight.absolute pe context job38 s38_5 b038_1 (8290703672839506172839520529/23765206913580246913580288000) (100031602664659041/100000000000000000) ⟨(335982199981554469/1000000000000000000),(910814070277659817/1000000000000000000),(27253372884676443/500000000000000000),(1458244082371283643/500000000000000000),(113159653665557/31250000000000000)⟩ ⟨(8290703672839506172839520529/23765206913580246913580288000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b038_1_check rfl (b038_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid38 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job38.block.steps, PrimeHeightJob r job38 s := by
  intro s hs
  change s∈[s38_0,s38_1,s38_2,s38_3,s38_4,s38_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s38_0_paid pe
  · exact s38_1_paid pe
  · exact s38_2_paid pe
  · exact s38_3_paid pe
  · exact s38_4_paid pe
  · exact s38_5_paid pe
#print axioms paid38
def s39_0 := job39.block.steps[0]'(by decide +kernel)
theorem s39_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job39 s39_0 :=
  S8FlexTree.price_substep r job39 _ s39_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ39K0End3D2.paid pe)
def s39_1 := job39.block.steps[1]'(by decide +kernel)
theorem s39_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job39 s39_1 :=
  S8FlexTree.price_substep r job39 _ s39_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ39K0End3D2.paid pe)
def s39_2 := job39.block.steps[2]'(by decide +kernel)
theorem s39_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job39 s39_2 :=
  S8FlexTree.price_substep r job39 _ s39_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ39K0End3D2.paid pe)
def s39_3 := job39.block.steps[3]'(by decide +kernel)
theorem s39_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job39 s39_3 :=
  S8FlexTree.price_substep r job39 _ s39_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ39K0End3D2.paid pe)
def s39_4 := job39.block.steps[4]'(by decide +kernel)
theorem s39_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job39 s39_4 :=
  S8FlexTree.price_substep r job39 _ s39_4 context.adm context.deg (by decide +kernel) (ActualCoupon250J39K4End4MixedD2.paid pe)
theorem paid39 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job39.block.steps, PrimeHeightJob r job39 s := by
  intro s hs
  change s∈[s39_0,s39_1,s39_2,s39_3,s39_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s39_0_paid pe
  · exact s39_1_paid pe
  · exact s39_2_paid pe
  · exact s39_3_paid pe
  · exact s39_4_paid pe
#print axioms paid39
end
end ClosedCusp.Dyadic250.Exec
