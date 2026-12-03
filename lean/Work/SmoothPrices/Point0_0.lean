import SmoothPrices.PointGroups
import SmoothPrices.Ctx0
import SmoothPrices.PairBank048
namespace K1Next.SmoothPrices.Row0.Point0
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s50_0 := (job 50).block.steps[0]'(by decide +kernel)
theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_0 :=
  absEntry pe ctx (job 50) s50_0 PairBank.p050 (18321606555555555555555587329/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(41969554849931561/125000000000000000),(512530420550296883/500000000000000000),(70687641554704009/250000000000000000),(733018410286553029/250000000000000000),(15086228837139931/1000000000000000000)⟩ ⟨(18321606555555555555555587329/53471715555555555555555648000),0,(257880456073453923/250000000000000000),1000000,8⟩ PairBank.p050_check rfl (PairBank.p050_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := (job 50).block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_1 :=
  absEntry pe ctx (job 50) s50_1 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(69899126560315099/500000000000000000),(368925613695384009/125000000000000000),(94465242356157/12500000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(45332280665411213/62500000000000000),1000000,8⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p50 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 50).block.steps, PrimeHeightJob r (job 50) s := by
  intro s hs
  change s ∈ [s50_0,s50_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s50_0_paid pe
  · exact s50_1_paid pe
def s51_0 := (job 51).block.steps[0]'(by decide +kernel)
theorem s51_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_0 :=
  absEntry pe ctx (job 51) s51_0 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(15178709007591961/500000000000000000),(2958320555321002561/1000000000000000000),(1648553080296933/1000000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(42249260103669753/125000000000000000),1000000,8⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := (job 51).block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_1 :=
  absEntry pe ctx (job 51) s51_1 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(48662552092484269/250000000000000000),(2958320555321002561/1000000000000000000),(10570437855689797/1000000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(855862732121997811/1000000000000000000),1000000,8⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := (job 51).block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_2 :=
  absEntry pe ctx (job 51) s51_2 PairBank.p053 (40332636333333333333333403309/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(330859673664084163/1000000000000000000),(16972736806100457/15625000000000000),(29418250326765721/100000000000000000),(2971987796851318603/1000000000000000000),(16122824136628793/1000000000000000000)⟩ ⟨(40332636333333333333333403309/120311360000000000000000208000),0,(263042005801934753/250000000000000000),1000000,8⟩ PairBank.p053_check rfl (PairBank.p053_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p51 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 51).block.steps, PrimeHeightJob r (job 51) s := by
  intro s hs
  change s ∈ [s51_0,s51_1,s51_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s51_0_paid pe
  · exact s51_1_paid pe
  · exact s51_2_paid pe
def s115_0 := (job 115).block.steps[0]'(by decide +kernel)
theorem s115_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_0 :=
  pointPaid ctx.row (job 115) s115_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),39505,2⟩ ⟨(303/5200),(129/80),(234973470681461287/1000000000000000000),(15013854285514704171/1000000000000000000),(321829026299508603/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_1 := (job 115).block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_1 :=
  pointPaid ctx.row (job 115) s115_1 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),25425,2⟩ ⟨(29/520),(129/80),(236927299380919871/1000000000000000000),(1559937099310511673/100000000000000000),(174990166389314387/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_2 := (job 115).block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_2 :=
  pointPaid ctx.row (job 115) s115_2 ⟨(1988042179487179487179491097/37018880000000000000000064000),(5/16),(233530744679027803/250000000000000000),17664,2⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(641/400),(239343211308084633/1000000000000000000),(16132235565444868609/1000000000000000000),(377853447137295019/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 115).block.steps, PrimeHeightJob r (job 115) s := by
  intro s hs
  change s ∈ [s115_0,s115_1,s115_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
def s116_0 := (job 116).block.steps[0]'(by decide +kernel)
theorem s116_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_0 :=
  pointPaid ctx.row (job 116) s116_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),16363,2⟩ ⟨(277/5200),(641/400),(239973809571550077/1000000000000000000),(16246042210818936919/1000000000000000000),(76828697748990729/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_1 := (job 116).block.steps[1]'(by decide +kernel)
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_1 :=
  pointPaid ctx.row (job 116) s116_1 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),10895,2⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(641/400),(48857080972640519/200000000000000000),(3375731117384818791/200000000000000000),(52708473040917119/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 116).block.steps, PrimeHeightJob r (job 116) s := by
  intro s hs
  change s ∈ [s116_0,s116_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
def s117_0 := (job 117).block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_0 :=
  pointPaid ctx.row (job 117) s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),10531,2⟩ ⟨(33/650),(641/400),(48946565154362817/200000000000000000),(16933810720194689801/1000000000000000000),(425168138560127817/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_1 := (job 117).block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_1 :=
  pointPaid ctx.row (job 117) s117_1 ⟨(251/5200),(5/16),(233530744679027803/250000000000000000),6777,2⟩ ⟨(251/5200),(127/80),(252190728803485467/1000000000000000000),(34583329519346069/1953125000000000),(95713302096199257/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_2 := (job 117).block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_2 :=
  pointPaid ctx.row (job 117) s117_2 ⟨(39199504504504504504504583/812914594594594594594596000),(5/16),(233530744679027803/250000000000000000),6720,2⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(127/80),(252369099894362003/1000000000000000000),(8860909308640403761/500000000000000000),(239856807410036923/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 117).block.steps, PrimeHeightJob r (job 117) s := by
  intro s hs
  change s ∈ [s117_0,s117_1,s117_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
def s118_0 := (job 118).block.steps[0]'(by decide +kernel)
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_0 :=
  pointPaid ctx.row (job 118) s118_0 ⟨(119/2600),(1/4),(412180317675032041/500000000000000000),4097,2⟩ ⟨(119/2600),(147/100),(103608199088270707/500000000000000000),(3747529931419272347/200000000000000000),(55074120167667203/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_1 := (job 118).block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_1 :=
  pointPaid ctx.row (job 118) s118_1 ⟨(43773771666666666666666755147/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),3893,2⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(147/100),(104331795454140747/500000000000000000),(9419933706464078007/500000000000000000),(8969139593982169/20000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 118).block.steps, PrimeHeightJob r (job 118) s := by
  intro s hs
  change s ∈ [s118_0,s118_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
def s119_0 := (job 119).block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_0 :=
  pointPaid ctx.row (job 119) s119_0 ⟨(9/208),(1/4),(412180317675032041/500000000000000000),2637,1⟩ ⟨(9/208),(147/100),(222637026727756363/1000000000000000000),(19658536585365853659/1000000000000000000),(20814191204199779/40000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_1 := (job 119).block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_1 :=
  pointPaid ctx.row (job 119) s119_1 ⟨(2285296111111111111111115779/53471715555555555555555648000),(1/4),(412180317675032041/500000000000000000),2401,1⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(147/100),(113484872175313397/500000000000000000),(19865839731226340577/1000000000000000000),(541564673077676673/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 119).block.steps, PrimeHeightJob r (job 119) s := by
  intro s hs
  change s ∈ [s119_0,s119_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
def s120_0 := (job 120).block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_0 :=
  pointPaid ctx.row (job 120) s120_0 ⟨(53/1300),(1/4),(412180317675032041/500000000000000000),1697,1⟩ ⟨(53/1300),(147/100),(247437671760000389/1000000000000000000),(10337309221495446967/500000000000000000),(79837577184500061/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_1 := (job 120).block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_1 :=
  pointPaid ctx.row (job 120) s120_1 ⟨(38496888333333333333333412897/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),1481,1⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(147/100),(32231778056897547/125000000000000000),(2626248951974074623/125000000000000000),(343510727343409227/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 120).block.steps, PrimeHeightJob r (job 120) s := by
  intro s hs
  change s ∈ [s120_0,s120_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
def s121_0 := (job 121).block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_0 :=
  pointPaid ctx.row (job 121) s121_0 ⟨(199/5200),(3/16),(727495707309100677/1000000000000000000),1026,1⟩ ⟨(199/5200),(563/400),(230035611682628389/1000000000000000000),(109780597709499109/5000000000000000),(133866697460320771/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_1 := (job 121).block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_1 :=
  pointPaid ctx.row (job 121) s121_1 ⟨(8964611666666666666666685443/240622720000000000000000416000),(3/16),(727495707309100677/1000000000000000000),858,1⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(563/400),(249432729043342287/1000000000000000000),(4491148395857978229/200000000000000000),(94831355532856343/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 121).block.steps, PrimeHeightJob r (job 121) s := by
  intro s hs
  change s ∈ [s121_0,s121_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
def s122_0 := (job 122).block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_0 :=
  pointPaid ctx.row (job 122) s122_0 ⟨(5214642407407407407407418369/142591241481481481481481728000),(3/16),(727495707309100677/1000000000000000000),760,1⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(563/400),(132566887837293009/500000000000000000),(22806720986705567567/1000000000000000000),(831403638554326559/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 122).block.steps, PrimeHeightJob r (job 122) s := by
  intro s hs
  change s ∈ [s122_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s122_0_paid pe
def s123_0 := (job 123).block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 123) s123_0 :=
  pointPaid ctx.row (job 123) s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(3/16),(727495707309100677/1000000000000000000),674,1⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(563/400),(2211861594024621/7812500000000000),(23168845670173344967/1000000000000000000),(457876825647289729/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 123).block.steps, PrimeHeightJob r (job 123) s := by
  intro s hs
  change s ∈ [s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s123_0_paid pe
def s124_0 := (job 124).block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_0 :=
  pointPaid ctx.row (job 124) s124_0 ⟨(93/2600),(3/16),(727495707309100677/1000000000000000000),660,1⟩ ⟨(93/2600),(563/400),(57308374666100399/200000000000000000),(23231292108518380631/1000000000000000000),(465874545877196991/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s124_1 := (job 124).block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_1 :=
  pointPaid ctx.row (job 124) s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(3/16),(727495707309100677/1000000000000000000),597,1⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(563/400),(304190412995719791/1000000000000000000),(23542655508019035677/1000000000000000000),(507694124875993859/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 124).block.steps, PrimeHeightJob r (job 124) s := by
  intro s hs
  change s ∈ [s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
def slots : List ℕ := [50, 51, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p50 pe
  · exact p51 pe
  · exact p115 pe
  · exact p116 pe
  · exact p117 pe
  · exact p118 pe
  · exact p119 pe
  · exact p120 pe
  · exact p121 pe
  · exact p122 pe
  · exact p123 pe
  · exact p124 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row0.Point0
