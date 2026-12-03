import SmoothPrices.PointGroups
import SmoothPrices.Ctx1
import SmoothPrices.PairBank048
import SmoothPrices.CtxPool
import SmoothPrices.PairBank108
namespace K1Next.SmoothPrices.Row1.Point0
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s50_0 := (job 50).block.steps[0]'(by decide +kernel)
theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_0 :=
  absEntry pe ctx (job 50) s50_0 PairBank.p050 (18321606555555555555555587329/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(41969554849931561/125000000000000000),(512530420550296883/500000000000000000),(331755001763982171/1000000000000000000),(2936603214615353203/1000000000000000000),(16369222616452677/1000000000000000000)⟩ ⟨(18321606555555555555555587329/53471715555555555555555648000),0,(1117228441227711731/1000000000000000000),1000000,9⟩ PairBank.p050_check rfl (PairBank.p050_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := (job 50).block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_1 :=
  absEntry pe ctx (job 50) s50_1 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(151775182607476141/1000000000000000000),(1478025282441323709/500000000000000000),(7587857794172797/1000000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(9445906412087461/12500000000000000),1000000,9⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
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
  absEntry pe ctx (job 51) s51_0 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(3516839204220303/125000000000000000),(118526769232697563/40000000000000000),(141316798371201/100000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(4066909477775203/12500000000000000),1000000,9⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := (job 51).block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_1 :=
  absEntry pe ctx (job 51) s51_1 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(54794587245253211/250000000000000000),(118526769232697563/40000000000000000),(1376128390423413/125000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(113512080037999119/125000000000000000),1000000,9⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := (job 51).block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_2 :=
  absEntry pe ctx (job 51) s51_2 PairBank.p053 (40332636333333333333333403309/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(330859673664084163/1000000000000000000),(16972736806100457/15625000000000000),(346610036599765241/1000000000000000000),(1488459957920823589/500000000000000000),(17570980879640893/1000000000000000000)⟩ ⟨(40332636333333333333333403309/120311360000000000000000208000),0,(1142081893707712117/1000000000000000000),1000000,8⟩ PairBank.p053_check rfl (PairBank.p053_gram pe) rfl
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
  pointPaid ctx.row (job 115) s115_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),107375,2⟩ ⟨(303/5200),(649/400),(232749888216374979/1000000000000000000),(1898998330550918197/125000000000000000),(150324861572588747/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_1 := (job 115).block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_1 :=
  pointPaid ctx.row (job 115) s115_1 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),66203,2⟩ ⟨(29/520),(129/80),(233554007263609559/1000000000000000000),(3160675521542367269/200000000000000000),(326183752860635919/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_2 := (job 115).block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_2 :=
  pointPaid ctx.row (job 115) s115_2 ⟨(1988042179487179487179491097/37018880000000000000000064000),(5/16),(233530744679027803/250000000000000000),44395,2⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(129/80),(117292744559468573/500000000000000000),(8168353305702908411/500000000000000000),(349805803851585189/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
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
  pointPaid ctx.row (job 116) s116_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),40818,2⟩ ⟨(277/5200),(129/80),(117430071948804177/500000000000000000),(4113356725863046443/250000000000000000),(355169879489110791/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_1 := (job 116).block.steps[1]'(by decide +kernel)
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_1 :=
  pointPaid ctx.row (job 116) s116_1 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),26124,2⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(129/80),(118390217033722323/500000000000000000),(17102616987685949397/1000000000000000000),(386478006546163489/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 116).block.steps, PrimeHeightJob r (job 116) s := by
  intro s hs
  change s ∈ [s116_0,s116_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
def s117_0 := (job 117).block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_0 :=
  pointPaid ctx.row (job 117) s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),25167,2⟩ ⟨(33/650),(129/80),(29622947052376747/125000000000000000),(8579623992265714263/500000000000000000),(97334870400657331/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_1 := (job 117).block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_1 :=
  pointPaid ctx.row (job 117) s117_1 ⟨(251/5200),(5/16),(233530744679027803/250000000000000000),15516,2⟩ ⟨(251/5200),(641/400),(12022077052656731/50000000000000000),(4485829824209611657/250000000000000000),(431471458883212647/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_2 := (job 117).block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_2 :=
  pointPaid ctx.row (job 117) s117_2 ⟨(39199504504504504504504583/812914594594594594594596000),(5/16),(233530744679027803/250000000000000000),15372,2⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(641/400),(60131554893109513/250000000000000000),(17958881157581787813/1000000000000000000),(216180754265970611/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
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
  pointPaid ctx.row (job 118) s118_0 ⟨(119/2600),(3/8),(1058500008306337343/1000000000000000000),10184,2⟩ ⟨(119/2600),(333/200),(157414716624988677/500000000000000000),(9341940423162583519/500000000000000000),(611100786405144873/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_1 := (job 118).block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_1 :=
  pointPaid ctx.row (job 118) s118_1 ⟨(43773771666666666666666755147/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),9046,2⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(127/80),(15433450577152549/62500000000000000),(9456864531270372863/500000000000000000),(491717920530873907/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 118).block.steps, PrimeHeightJob r (job 118) s := by
  intro s hs
  change s ∈ [s118_0,s118_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
def s119_0 := (job 119).block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_0 :=
  pointPaid ctx.row (job 119) s119_0 ⟨(9/208),(1/4),(412180317675032041/500000000000000000),5541,2⟩ ⟨(9/208),(61/40),(200070544154084183/1000000000000000000),(19853015946383175411/1000000000000000000),(438838732027686557/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_1 := (job 119).block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_1 :=
  pointPaid ctx.row (job 119) s119_1 ⟨(2285296111111111111111115779/53471715555555555555555648000),(1/4),(412180317675032041/500000000000000000),5000,2⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(61/40),(25281897195835251/125000000000000000),(5016115771465827733/250000000000000000),(226491561155525177/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 119).block.steps, PrimeHeightJob r (job 119) s := by
  intro s hs
  change s ∈ [s119_0,s119_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
def s120_0 := (job 120).block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_0 :=
  pointPaid ctx.row (job 120) s120_0 ⟨(53/1300),(1/4),(412180317675032041/500000000000000000),3416,2⟩ ⟨(53/1300),(147/100),(212740490020475767/1000000000000000000),(5250547645125958379/250000000000000000),(65237303691542897/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_1 := (job 120).block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_1 :=
  pointPaid ctx.row (job 120) s120_1 ⟨(38496888333333333333333412897/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),2942,1⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(147/100),(218099044839347819/1000000000000000000),(21348364334918002341/1000000000000000000),(552543341879154453/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 120).block.steps, PrimeHeightJob r (job 120) s := by
  intro s hs
  change s ∈ [s120_0,s120_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
def s121_0 := (job 121).block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_0 :=
  pointPaid ctx.row (job 121) s121_0 ⟨(199/5200),(1/4),(412180317675032041/500000000000000000),2106,1⟩ ⟨(199/5200),(147/100),(46762035250469193/200000000000000000),(22166028466151289647/1000000000000000000),(318908007651319173/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_1 := (job 121).block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_1 :=
  pointPaid ctx.row (job 121) s121_1 ⟨(8964611666666666666666685443/240622720000000000000000416000),(1/4),(412180317675032041/500000000000000000),1731,1⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(147/100),(246046797342831459/1000000000000000000),(4535072107923804977/200000000000000000),(701865924772330029/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 121).block.steps, PrimeHeightJob r (job 121) s := by
  intro s hs
  change s ∈ [s121_0,s121_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
def s122_0 := (job 122).block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_0 :=
  pointPaid ctx.row (job 122) s122_0 ⟨(5214642407407407407407418369/142591241481481481481481728000),(1/4),(412180317675032041/500000000000000000),1516,1⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(147/100),(15997075622476637/62500000000000000),(11516646512530205037/500000000000000000),(75295690228220383/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 122).block.steps, PrimeHeightJob r (job 122) s := by
  intro s hs
  change s ∈ [s122_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s122_0_paid pe
def s123_0 := (job 123).block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 123) s123_0 :=
  pointPaid ctx.row (job 123) s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(1/4),(412180317675032041/500000000000000000),1328,1⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(147/100),(267417873236479377/1000000000000000000),(11701353365854558353/500000000000000000),(811675030741695101/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 123).block.steps, PrimeHeightJob r (job 123) s := by
  intro s hs
  change s ∈ [s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s123_0_paid pe
def s124_0 := (job 124).block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_0 :=
  pointPaid ctx.row (job 124) s124_0 ⟨(93/2600),(1/4),(412180317675032041/500000000000000000),1298,1⟩ ⟨(93/2600),(147/100),(269575062660049089/1000000000000000000),(5866605476518280557/250000000000000000),(411303133426409809/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s124_1 := (job 124).block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_1 :=
  pointPaid ctx.row (job 124) s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(3/16),(727495707309100677/1000000000000000000),1092,1⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(563/400),(112085121431930649/500000000000000000),(4789987604776804311/200000000000000000),(713098768019152227/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 124).block.steps, PrimeHeightJob r (job 124) s := by
  intro s hs
  change s ∈ [s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
def s125_0 := (job 125).block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_0 :=
  pointPaid ctx.row (job 125) s125_0 ⟨(11073335000000000000000023549/320830293333333333333333888000),(3/16),(727495707309100677/1000000000000000000),957,1⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(563/400),(237107847638916369/1000000000000000000),(24349594644771827227/1000000000000000000),(77919451539446989/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 125).block.steps, PrimeHeightJob r (job 125) s := by
  intro s hs
  change s ∈ [s125_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s125_0_paid pe
def s126_0 := (job 126).block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 126) s126_0 :=
  pointPaid ctx.row (job 126) s126_0 ⟨(130241578333333333333333611463/3849963520000000000000006656000),(3/16),(727495707309100677/1000000000000000000),838,1⟩ ⟨(130241578333333333333333611463/3849963520000000000000006656000),(563/400),(126155226654522017/500000000000000000),(24762815894624035673/1000000000000000000),(857032021198461099/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 126).block.steps, PrimeHeightJob r (job 126) s := by
  intro s hs
  change s ∈ [s126_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s126_0_paid pe
def slots : List ℕ := [50, 51, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact p125 pe
  · exact p126 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row1.Point0

namespace K1Next.SmoothPrices.Row2.Point0
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s50_0 := (job 50).block.steps[0]'(by decide +kernel)
theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_0 :=
  absEntry pe ctx (job 50) s50_0 PairBank.p050 (18321606555555555555555587329/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(41969554849931561/125000000000000000),(512530420550296883/500000000000000000),(195385524527589931/500000000000000000),(588081524286445951/200000000000000000),(4321762321872617/250000000000000000)⟩ ⟨(18321606555555555555555587329/53471715555555555555555648000),0,(606207076974335179/500000000000000000),1000000,10⟩ PairBank.p050_check rfl (PairBank.p050_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := (job 50).block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_1 :=
  absEntry pe ctx (job 50) s50_1 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(82537536983500933/500000000000000000),(147997633935560789/50000000000000000),(7399683893253679/1000000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(157617338303399117/200000000000000000),1000000,9⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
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
  absEntry pe ctx (job 51) s51_0 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(25592152903736441/1000000000000000000),(2967242357193364587/1000000000000000000),(576365114633531/500000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(15515174289295029/50000000000000000),1000000,9⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := (job 51).block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_1 :=
  absEntry pe ctx (job 51) s51_1 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(24746203473805873/100000000000000000),(2967242357193364587/1000000000000000000),(5573133473988597/500000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(241227903145240563/250000000000000000),1000000,9⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := (job 51).block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_2 :=
  absEntry pe ctx (job 51) s51_2 PairBank.p119 (40101268333333333333333402909/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(164625192615275127/500000000000000000),(43790784231112349/40000000000000000),(6644671605586249/100000000000000000),(2995110700098847031/1000000000000000000),(30491861713441/10000000000000000)⟩ ⟨(40101268333333333333333402909/120311360000000000000000208000),0,(500000000000000009/1000000000000000000),1000000,9⟩ PairBank.p119_check rfl (PairBank.p119_gram pe) rfl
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
  pointPaid ctx.row (job 115) s115_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),371903,2⟩ ⟨(303/5200),(649/400),(115915658558149771/500000000000000000),(3838665714841975469/250000000000000000),(274479043846061227/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_1 := (job 115).block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_1 :=
  pointPaid ctx.row (job 115) s115_1 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),217399,2⟩ ⟨(29/520),(649/400),(116048091781298387/500000000000000000),(15967605871435802261/1000000000000000000),(927869455634863/3125000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_2 := (job 115).block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_2 :=
  pointPaid ctx.row (job 115) s115_2 ⟨(1988042179487179487179491097/37018880000000000000000064000),(5/16),(233530744679027803/250000000000000000),139503,2⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(649/400),(232452337831353571/1000000000000000000),(8256134083951889991/500000000000000000),(79442044981949251/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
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
  pointPaid ctx.row (job 116) s116_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),127082,2⟩ ⟨(277/5200),(649/400),(232549521080296229/1000000000000000000),(1663151975256572473/100000000000000000),(64491269945252743/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_1 := (job 116).block.steps[1]'(by decide +kernel)
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_1 :=
  pointPaid ctx.row (job 116) s116_1 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),77430,2⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(129/80),(233249828928971027/1000000000000000000),(17307774784691933941/1000000000000000000),(174994511435981217/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 116).block.steps, PrimeHeightJob r (job 116) s := by
  intro s hs
  change s ∈ [s116_0,s116_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
def s117_0 := (job 117).block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_0 :=
  pointPaid ctx.row (job 117) s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),74286,2⟩ ⟨(33/650),(129/80),(233325730072188763/1000000000000000000),(1736577489082168153/100000000000000000),(35242530517430703/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_1 := (job 117).block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_1 :=
  pointPaid ctx.row (job 117) s117_1 ⟨(251/5200),(5/16),(233530744679027803/250000000000000000),43424,2⟩ ⟨(251/5200),(129/80),(234655561569768553/1000000000000000000),(18153916979973912377/1000000000000000000),(193459013413259011/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_2 := (job 117).block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_2 :=
  pointPaid ctx.row (job 117) s117_2 ⟨(39199504504504504504504583/812914594594594594594596000),(5/16),(233530744679027803/250000000000000000),42976,2⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(129/80),(58672240374699477/250000000000000000),(18169846440379793313/1000000000000000000),(12113876752476349/31250000000000000)⟩ (by decide +kernel) rfl ctx.geometry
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
  pointPaid ctx.row (job 118) s118_0 ⟨(119/2600),(5/16),(233530744679027803/250000000000000000),25384,2⟩ ⟨(119/2600),(129/80),(236936165886316693/1000000000000000000),(19016999557931117631/1000000000000000000),(214101547057550141/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_1 := (job 118).block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_1 :=
  pointPaid ctx.row (job 118) s118_1 ⟨(43773771666666666666666755147/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),23853,2⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(129/80),(11864458135877941/50000000000000000),(764891856786361097/40000000000000000),(86708142244125289/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 118).block.steps, PrimeHeightJob r (job 118) s := by
  intro s hs
  change s ∈ [s118_0,s118_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
def s119_0 := (job 119).block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_0 :=
  pointPaid ctx.row (job 119) s119_0 ⟨(9/208),(5/16),(233530744679027803/250000000000000000),14838,2⟩ ⟨(9/208),(641/400),(30106834685945079/125000000000000000),(19983108108108108109/1000000000000000000),(24004096297212617/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_1 := (job 119).block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_1 :=
  pointPaid ctx.row (job 119) s119_1 ⟨(2285296111111111111111115779/53471715555555555555555648000),(5/16),(233530744679027803/250000000000000000),13239,2⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(641/400),(120998910454493229/500000000000000000),(20197350406185865051/1000000000000000000),(2463077234362027/5000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 119).block.steps, PrimeHeightJob r (job 119) s := by
  intro s hs
  change s ∈ [s119_0,s119_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
def s120_0 := (job 120).block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_0 :=
  pointPaid ctx.row (job 120) s120_0 ⟨(53/1300),(5/16),(233530744679027803/250000000000000000),8674,2⟩ ⟨(53/1300),(127/80),(247606335664555849/1000000000000000000),(84248008189789469/4000000000000000),(273807317531925171/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_1 := (job 120).block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_1 :=
  pointPaid ctx.row (job 120) s120_1 ⟨(38496888333333333333333412897/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),7348,2⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(127/80),(50111715143883161/200000000000000000),(21410166666867994691/1000000000000000000),(572347724296619143/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 120).block.steps, PrimeHeightJob r (job 120) s := by
  intro s hs
  change s ∈ [s120_0,s120_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
def s121_0 := (job 121).block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_0 :=
  pointPaid ctx.row (job 121) s121_0 ⟨(199/5200),(5/16),(233530744679027803/250000000000000000),5070,2⟩ ⟨(199/5200),(127/80),(259303488130070519/1000000000000000000),(22232663033264423981/1000000000000000000),(127600272472403339/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_1 := (job 121).block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_1 :=
  pointPaid ctx.row (job 121) s121_1 ⟨(8964611666666666666666685443/240622720000000000000000416000),(1/4),(412180317675032041/500000000000000000),3831,2⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(147/100),(209134706867167547/1000000000000000000),(5751238272369806703/250000000000000000),(275811562248061873/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 121).block.steps, PrimeHeightJob r (job 121) s := by
  intro s hs
  change s ∈ [s121_0,s121_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
def s122_0 := (job 122).block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_0 :=
  pointPaid ctx.row (job 122) s122_0 ⟨(5214642407407407407407418369/142591241481481481481481728000),(1/4),(412180317675032041/500000000000000000),3307,1⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(147/100),(213799058330099687/1000000000000000000),(23373451037755730447/1000000000000000000),(58186978104439889/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 122).block.steps, PrimeHeightJob r (job 122) s := by
  intro s hs
  change s ∈ [s122_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s122_0_paid pe
def s123_0 := (job 123).block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 123) s123_0 :=
  pointPaid ctx.row (job 123) s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(1/4),(412180317675032041/500000000000000000),2854,1⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(147/100),(54826404702943869/250000000000000000),(23753946512768372847/1000000000000000000),(308077437703156963/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 123).block.steps, PrimeHeightJob r (job 123) s := by
  intro s hs
  change s ∈ [s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s123_0_paid pe
def s124_0 := (job 124).block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_0 :=
  pointPaid ctx.row (job 124) s124_0 ⟨(93/2600),(1/4),(412180317675032041/500000000000000000),2784,1⟩ ⟨(93/2600),(147/100),(220321659156551903/1000000000000000000),(23819591261451726569/1000000000000000000),(622384677818107387/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s124_1 := (job 124).block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_1 :=
  pointPaid ctx.row (job 124) s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),2463,1⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(147/100),(22574810592896903/100000000000000000),(2414703513233000809/100000000000000000),(131020064407546611/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 124).block.steps, PrimeHeightJob r (job 124) s := by
  intro s hs
  change s ∈ [s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
def s125_0 := (job 125).block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_0 :=
  pointPaid ctx.row (job 125) s125_0 ⟨(11073335000000000000000023549/320830293333333333333333888000),(1/4),(412180317675032041/500000000000000000),2126,1⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(147/100),(233283884934104683/1000000000000000000),(982134104145384399/40000000000000000),(34979436197219879/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 125).block.steps, PrimeHeightJob r (job 125) s := by
  intro s hs
  change s ∈ [s125_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s125_0_paid pe
def s126_0 := (job 126).block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 126) s126_0 :=
  pointPaid ctx.row (job 126) s126_0 ⟨(130241578333333333333333611463/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),1835,1⟩ ⟨(130241578333333333333333611463/3849963520000000000000006656000),(147/100),(242127680343097191/1000000000000000000),(24973578153864593029/1000000000000000000),(375392318013887631/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 126).block.steps, PrimeHeightJob r (job 126) s := by
  intro s hs
  change s ∈ [s126_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s126_0_paid pe
def slots : List ℕ := [50, 51, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact p125 pe
  · exact p126 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row2.Point0

namespace K1Next.SmoothPrices.Row3.Point0
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s50_0 := (job 50).block.steps[0]'(by decide +kernel)
theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_0 :=
  absEntry pe ctx (job 50) s50_0 PairBank.p050 (18321606555555555555555587329/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(41969554849931561/125000000000000000),(512530420550296883/500000000000000000),(453081978683587981/1000000000000000000),(2943297724390860263/1000000000000000000),(17939595661979759/1000000000000000000)⟩ ⟨(18321606555555555555555587329/53471715555555555555555648000),0,(1305503984333527753/1000000000000000000),1000000,10⟩ PairBank.p050_check rfl (PairBank.p050_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := (job 50).block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_1 :=
  absEntry pe ctx (job 50) s50_1 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(178145457608904131/1000000000000000000),(2962917134785292713/1000000000000000000),(446729969512713/62500000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(102326282586823143/125000000000000000),1000000,10⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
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
  absEntry pe ctx (job 51) s51_0 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(11615147028979897/500000000000000000),(1485168514497094059/500000000000000000),(23416476022447/25000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(147804332804201899/500000000000000000),1000000,10⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := (job 51).block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_1 :=
  absEntry pe ctx (job 51) s51_1 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(69059956447536829/250000000000000000),(1485168514497094059/500000000000000000),(2227630262766643/200000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(254843148361284327/250000000000000000),1000000,10⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := (job 51).block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_2 :=
  absEntry pe ctx (job 51) s51_2 PairBank.p119 (40101268333333333333333402909/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(164625192615275127/500000000000000000),(43790784231112349/40000000000000000),(66460008721941119/1000000000000000000),(2998313535296440223/1000000000000000000),(2730278401994323/1000000000000000000)⟩ ⟨(40101268333333333333333402909/120311360000000000000000208000),0,(500000000000000009/1000000000000000000),1000000,10⟩ PairBank.p119_check rfl (PairBank.p119_gram pe) rfl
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
  pointPaid ctx.row (job 115) s115_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),1327741,2⟩ ⟨(303/5200),(649/400),(115781560412930589/500000000000000000),(7740151204077196203/500000000000000000),(50003538959762407/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_1 := (job 115).block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_1 :=
  pointPaid ctx.row (job 115) s115_1 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),734900,2⟩ ⟨(29/520),(649/400),(115823644884634663/500000000000000000),(3220704167844467477/200000000000000000),(270475302071382619/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_2 := (job 115).block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_2 :=
  pointPaid ctx.row (job 115) s115_2 ⟨(1988042179487179487179491097/37018880000000000000000064000),(5/16),(233530744679027803/250000000000000000),450777,2⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(649/400),(9270644874252423/40000000000000000),(8328827865605223861/500000000000000000),(7234761372013639/25000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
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
  pointPaid ctx.row (job 116) s116_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),406764,2⟩ ⟨(277/5200),(649/400),(4635987665147447/20000000000000000),(16779024256149123611/1000000000000000000),(293627637137052527/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_1 := (job 116).block.steps[1]'(by decide +kernel)
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_1 :=
  pointPaid ctx.row (job 116) s116_1 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),235660,2⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(649/400),(116023386408658451/500000000000000000),(8727344905235637381/500000000000000000),(317865671186982817/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 116).block.steps, PrimeHeightJob r (job 116) s := by
  intro s hs
  change s ∈ [s116_0,s116_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
def s117_0 := (job 117).block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_0 :=
  pointPaid ctx.row (job 117) s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),225142,2⟩ ⟨(33/650),(649/400),(46414850659775391/200000000000000000),(3502736085587216571/200000000000000000),(32003596939450541/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_1 := (job 117).block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_1 :=
  pointPaid ctx.row (job 117) s117_1 ⟨(251/5200),(5/16),(233530744679027803/250000000000000000),124615,2⟩ ⟨(251/5200),(649/400),(232571131015518539/1000000000000000000),(9157807498856881573/500000000000000000),(350470186151754301/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_2 := (job 117).block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_2 :=
  pointPaid ctx.row (job 117) s117_2 ⟨(39199504504504504504504583/812914594594594594594596000),(5/16),(233530744679027803/250000000000000000),123199,2⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(649/400),(9303357034293583/40000000000000000),(9165914808962021971/500000000000000000),(351104350408062177/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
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
  pointPaid ctx.row (job 118) s118_0 ⟨(119/2600),(5/16),(233530744679027803/250000000000000000),68974,2⟩ ⟨(119/2600),(129/80),(116734857099634283/500000000000000000),(9604447807941015593/500000000000000000),(386665413333852591/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_1 := (job 118).block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_1 :=
  pointPaid ctx.row (job 118) s118_1 ⟨(43773771666666666666666755147/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),64407,2⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(129/80),(116806260473203023/500000000000000000),(9658167126882599083/500000000000000000),(48899791047321067/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 118).block.steps, PrimeHeightJob r (job 118) s := by
  intro s hs
  change s ∈ [s118_0,s118_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
def s119_0 := (job 119).block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_0 :=
  pointPaid ctx.row (job 119) s119_0 ⟨(9/208),(5/16),(233530744679027803/250000000000000000),38177,2⟩ ⟨(9/208),(129/80),(47019208313122877/200000000000000000),(2522235340417158599/125000000000000000),(429199175458070493/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_1 := (job 119).block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_1 :=
  pointPaid ctx.row (job 119) s119_1 ⟨(2285296111111111111111115779/53471715555555555555555648000),(5/16),(233530744679027803/250000000000000000),33671,2⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(129/80),(235584200699572109/1000000000000000000),(10198172313828421903/500000000000000000),(219677002544826369/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 119).block.steps, PrimeHeightJob r (job 119) s := by
  intro s hs
  change s ∈ [s119_0,s119_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
def s120_0 := (job 120).block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_0 :=
  pointPaid ctx.row (job 120) s120_0 ⟨(53/1300),(5/16),(233530744679027803/250000000000000000),21130,2⟩ ⟨(53/1300),(129/80),(5951099302404969/25000000000000000),(10624911928780431197/500000000000000000),(481444674435302989/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_1 := (job 120).block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_1 :=
  pointPaid ctx.row (job 120) s120_1 ⟨(38496888333333333333333412897/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),17602,2⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(641/400),(9574845438238089/40000000000000000),(21622499950173965249/1000000000000000000),(501134689671880249/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 120).block.steps, PrimeHeightJob r (job 120) s := by
  intro s hs
  change s ∈ [s120_0,s120_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
def s121_0 := (job 121).block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_0 :=
  pointPaid ctx.row (job 121) s121_0 ⟨(199/5200),(5/16),(233530744679027803/250000000000000000),11695,2⟩ ⟨(199/5200),(641/400),(4868014735615627/20000000000000000),(22461711001296744121/1000000000000000000),(137354290068292279/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_1 := (job 121).block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_1 :=
  pointPaid ctx.row (job 121) s121_1 ⟨(8964611666666666666666685443/240622720000000000000000416000),(5/16),(233530744679027803/250000000000000000),9202,2⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(127/80),(2466700855738977/10000000000000000),(23015836000104784233/1000000000000000000),(146100894941948773/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 121).block.steps, PrimeHeightJob r (job 121) s := by
  intro s hs
  change s ∈ [s121_0,s121_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
def s122_0 := (job 122).block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_0 :=
  pointPaid ctx.row (job 122) s122_0 ⟨(5214642407407407407407418369/142591241481481481481481728000),(5/16),(233530744679027803/250000000000000000),7825,2⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(127/80),(49875988115735753/200000000000000000),(23384685475165747801/1000000000000000000),(304841251062512111/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 122).block.steps, PrimeHeightJob r (job 122) s := by
  intro s hs
  change s ∈ [s122_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s122_0_paid pe
def s123_0 := (job 123).block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 123) s123_0 :=
  pointPaid ctx.row (job 123) s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(5/16),(233530744679027803/250000000000000000),6653,2⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(127/80),(50516545543936909/200000000000000000),(11882774894029876859/500000000000000000),(637543027871380563/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 123).block.steps, PrimeHeightJob r (job 123) s := by
  intro s hs
  change s ∈ [s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s123_0_paid pe
def s124_0 := (job 124).block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_0 :=
  pointPaid ctx.row (job 124) s124_0 ⟨(93/2600),(5/16),(233530744679027803/250000000000000000),6473,2⟩ ⟨(93/2600),(127/80),(253178874665375801/1000000000000000000),(23831258773112212173/1000000000000000000),(64254328940888947/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s124_1 := (job 124).block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_1 :=
  pointPaid ctx.row (job 124) s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),5657,2⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(127/80),(25636521358516873/100000000000000000),(24159025712199819077/1000000000000000000),(2611039802780217/3906250000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 124).block.steps, PrimeHeightJob r (job 124) s := by
  intro s hs
  change s ∈ [s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
def s125_0 := (job 125).block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_0 :=
  pointPaid ctx.row (job 125) s125_0 ⟨(11073335000000000000000023549/320830293333333333333333888000),(3/8),(1058500008306337343/1000000000000000000),5121,2⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(33/20),(166294768280545983/500000000000000000),(24419499980070138687/1000000000000000000),(4424311691591117/5000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 125).block.steps, PrimeHeightJob r (job 125) s := by
  intro s hs
  change s ∈ [s125_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s125_0_paid pe
def s126_0 := (job 126).block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 126) s126_0 :=
  pointPaid ctx.row (job 126) s126_0 ⟨(130241578333333333333333611463/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),4090,1⟩ ⟨(130241578333333333333333611463/3849963520000000000000006656000),(613/400),(266078514606544261/1000000000000000000),(12560534364435039571/500000000000000000),(750033868746195053/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 126).block.steps, PrimeHeightJob r (job 126) s := by
  intro s hs
  change s ∈ [s126_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s126_0_paid pe
def slots : List ℕ := [50, 51, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact p125 pe
  · exact p126 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row3.Point0

namespace K1Next.SmoothPrices.Row4.Point0
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s50_0 := (job 50).block.steps[0]'(by decide +kernel)
theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_0 :=
  absEntry pe ctx (job 50) s50_0 PairBank.p050 (18321606555555555555555587329/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(41969554849931561/125000000000000000),(512530420550296883/500000000000000000),(537852883020539891/1000000000000000000),(147306934230442893/50000000000000000),(4949359524676543/250000000000000000)⟩ ⟨(18321606555555555555555587329/53471715555555555555555648000),0,(284451427452218349/200000000000000000),1000000,11⟩ PairBank.p050_check rfl (PairBank.p050_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := (job 50).block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_1 :=
  absEntry pe ctx (job 50) s50_1 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(3465681333178827/40000000000000000),(593166258276149691/200000000000000000),(646360407521363/200000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(114167025200634903/200000000000000000),1000000,11⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_2 := (job 50).block.steps[2]'(by decide +kernel)
theorem s50_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_2 :=
  absEntry pe ctx (job 50) s50_2 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(194571639975134203/1000000000000000000),(593166258276149691/200000000000000000),(725764387524191/100000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(213858319489117613/250000000000000000),1000000,11⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p50 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 50).block.steps, PrimeHeightJob r (job 50) s := by
  intro s hs
  change s ∈ [s50_0,s50_1,s50_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s50_0_paid pe
  · exact s50_1_paid pe
  · exact s50_2_paid pe
def s51_0 := (job 51).block.steps[0]'(by decide +kernel)
theorem s51_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_0 :=
  absEntry pe ctx (job 51) s51_0 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(66506769243983/3125000000000000),(2973379441536796579/1000000000000000000),(79781903101287/100000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(282913900421064659/1000000000000000000),1000000,11⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := (job 51).block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_1 :=
  absEntry pe ctx (job 51) s51_1 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(38833111046626069/500000000000000000),(2973379441536796579/1000000000000000000),(2911526467401413/1000000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(108091727384792161/200000000000000000),1000000,11⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := (job 51).block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_2 :=
  absEntry pe ctx (job 51) s51_2 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(313757514501003611/1000000000000000000),(2973379441536796579/1000000000000000000),(11762041247724383/1000000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(543142070763629083/500000000000000000),1000000,11⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_3 := (job 51).block.steps[3]'(by decide +kernel)
theorem s51_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_3 :=
  absEntry pe ctx (job 51) s51_3 PairBank.p053 (40332636333333333333333403309/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(330859673664084163/1000000000000000000),(16972736806100457/15625000000000000),(9246376254709717/62500000000000000),(2987306501101781747/1000000000000000000),(174935459956223/31250000000000000)⟩ ⟨(40332636333333333333333403309/120311360000000000000000208000),0,(372959907085705489/500000000000000000),1000000,11⟩ PairBank.p053_check rfl (PairBank.p053_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_4 := (job 51).block.steps[4]'(by decide +kernel)
theorem s51_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_4 :=
  absEntry pe ctx (job 51) s51_4 PairBank.p119 (40101268333333333333333402909/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(164625192615275127/500000000000000000),(43790784231112349/40000000000000000),(66473304047217703/1000000000000000000),(3001462449436394889/1000000000000000000),(1269546066760687/500000000000000000)⟩ ⟨(40101268333333333333333402909/120311360000000000000000208000),0,(500000000000000009/1000000000000000000),1000000,11⟩ PairBank.p119_check rfl (PairBank.p119_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p51 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 51).block.steps, PrimeHeightJob r (job 51) s := by
  intro s hs
  change s ∈ [s51_0,s51_1,s51_2,s51_3,s51_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s51_0_paid pe
  · exact s51_1_paid pe
  · exact s51_2_paid pe
  · exact s51_3_paid pe
  · exact s51_4_paid pe
def s115_0 := (job 115).block.steps[0]'(by decide +kernel)
theorem s115_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_0 :=
  pointPaid ctx.row (job 115) s115_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),4199138,2⟩ ⟨(303/5200),(649/400),(231491781758905091/1000000000000000000),(78027898242947199/5000000000000000),(58926625385174543/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_1 := (job 115).block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_1 :=
  pointPaid ctx.row (job 115) s115_1 ⟨(593/10400),(5/16),(233530744679027803/250000000000000000),3047828,2⟩ ⟨(593/10400),(649/400),(57876060535257741/250000000000000000),(7958026851643387833/500000000000000000),(49022697286356339/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_2 := (job 115).block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_2 :=
  pointPaid ctx.row (job 115) s115_2 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),2212182,2⟩ ⟨(29/520),(649/400),(115760704874340691/500000000000000000),(162391323311331453/10000000000000000),(255099695957829797/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_3 := (job 115).block.steps[3]'(by decide +kernel)
theorem s115_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_3 :=
  pointPaid ctx.row (job 115) s115_3 ⟨(567/10400),(5/16),(233530744679027803/250000000000000000),1605651,2⟩ ⟨(567/10400),(649/400),(7235783221105541/31250000000000000),(8287799506721000567/500000000000000000),(66428869761011471/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_4 := (job 115).block.steps[4]'(by decide +kernel)
theorem s115_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_4 :=
  pointPaid ctx.row (job 115) s115_4 ⟨(1988042179487179487179491097/37018880000000000000000064000),(5/16),(233530744679027803/250000000000000000),1302649,2⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(649/400),(115782565247663053/500000000000000000),(16802802859398039283/1000000000000000000),(136504835282256147/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 115).block.steps, PrimeHeightJob r (job 115) s := by
  intro s hs
  change s ∈ [s115_0,s115_1,s115_2,s115_3,s115_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
  · exact s115_3_paid pe
  · exact s115_4_paid pe
def s116_0 := (job 116).block.steps[0]'(by decide +kernel)
theorem s116_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_0 :=
  pointPaid ctx.row (job 116) s116_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),1165417,2⟩ ⟨(277/5200),(649/400),(23157765271186863/100000000000000000),(1692630353873943773/100000000000000000),(277017467635735413/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_1 := (job 116).block.steps[1]'(by decide +kernel)
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_1 :=
  pointPaid ctx.row (job 116) s116_1 ⟨(541/10400),(5/16),(233530744679027803/250000000000000000),845886,2⟩ ⟨(541/10400),(649/400),(115811277679824793/500000000000000000),(17292169168986305103/1000000000000000000),(70573679686569/244140625000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_2 := (job 116).block.steps[2]'(by decide +kernel)
theorem s116_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_2 :=
  pointPaid ctx.row (job 116) s116_2 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),645099,2⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(649/400),(9266941315842027/40000000000000000),(704565027567332773/40000000000000000),(749752295817839/2500000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 116).block.steps, PrimeHeightJob r (job 116) s := by
  intro s hs
  change s ∈ [s116_0,s116_1,s116_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
def s117_0 := (job 117).block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_0 :=
  pointPaid ctx.row (job 117) s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),613963,2⟩ ⟨(33/650),(649/400),(231684424569865243/1000000000000000000),(17674200755729684227/1000000000000000000),(301945654486138979/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_1 := (job 117).block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_1 :=
  pointPaid ctx.row (job 117) s117_1 ⟨(103/2080),(5/16),(233530744679027803/250000000000000000),445628,2⟩ ⟨(103/2080),(649/400),(57942418403677419/250000000000000000),(3614698791281694471/200000000000000000),(157864699037610897/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_2 := (job 117).block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_2 :=
  pointPaid ctx.row (job 117) s117_2 ⟨(251/5200),(5/16),(233530744679027803/250000000000000000),323446,2⟩ ⟨(251/5200),(649/400),(1855097144024731/8000000000000000),(9245622864408126507/500000000000000000),(330519270174865189/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_3 := (job 117).block.steps[3]'(by decide +kernel)
theorem s117_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_3 :=
  pointPaid ctx.row (job 117) s117_3 ⟨(39199504504504504504504583/812914594594594594594596000),(5/16),(233530744679027803/250000000000000000),319467,2⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(649/400),(231892479735358541/1000000000000000000),(4626943237085305939/250000000000000000),(33111235980323721/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 117).block.steps, PrimeHeightJob r (job 117) s := by
  intro s hs
  change s ∈ [s117_0,s117_1,s117_2,s117_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
  · exact s117_3_paid pe
def s118_0 := (job 118).block.steps[0]'(by decide +kernel)
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_0 :=
  pointPaid ctx.row (job 118) s118_0 ⟨(489/10400),(5/16),(233530744679027803/250000000000000000),234764,2⟩ ⟨(489/10400),(649/400),(232049017818082177/1000000000000000000),(9464383157709215267/500000000000000000),(86607790540479131/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_1 := (job 118).block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_1 :=
  pointPaid ctx.row (job 118) s118_1 ⟨(119/2600),(5/16),(233530744679027803/250000000000000000),170397,2⟩ ⟨(119/2600),(649/400),(2903401247474149/12500000000000000),(9693746485131673043/500000000000000000),(45450469210684517/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_2 := (job 118).block.steps[2]'(by decide +kernel)
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_2 :=
  pointPaid ctx.row (job 118) s118_2 ⟨(43773771666666666666666755147/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),158206,2⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(649/400),(23233480973408827/100000000000000000),(9748472219357832663/500000000000000000),(367778712772166913/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 118).block.steps, PrimeHeightJob r (job 118) s := by
  intro s hs
  change s ∈ [s118_0,s118_1,s118_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
def s119_0 := (job 119).block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_0 :=
  pointPaid ctx.row (job 119) s119_0 ⟨(463/10400),(5/16),(233530744679027803/250000000000000000),123678,2⟩ ⟨(463/10400),(649/400),(116289782420962271/500000000000000000),(9934502865721980497/500000000000000000),(11943927219058237/31250000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_1 := (job 119).block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_1 :=
  pointPaid ctx.row (job 119) s119_1 ⟨(9/208),(5/16),(233530744679027803/250000000000000000),89768,2⟩ ⟨(9/208),(129/80),(233003396521531243/1000000000000000000),(20389923329682365827/1000000000000000000),(403079343363392953/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_2 := (job 119).block.steps[2]'(by decide +kernel)
theorem s119_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_2 :=
  pointPaid ctx.row (job 119) s119_2 ⟨(2285296111111111111111115779/53471715555555555555555648000),(5/16),(233530744679027803/250000000000000000),78347,2⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(129/80),(58307210000676881/250000000000000000),(20613026184625762491/1000000000000000000),(103063300762917413/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 119).block.steps, PrimeHeightJob r (job 119) s := by
  intro s hs
  change s ∈ [s119_0,s119_1,s119_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
def s120_0 := (job 120).block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_0 :=
  pointPaid ctx.row (job 120) s120_0 ⟨(437/10400),(5/16),(233530744679027803/250000000000000000),65156,2⟩ ⟨(437/10400),(129/80),(116793862907048001/500000000000000000),(1046160071032785227/50000000000000000),(53159048526121937/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_1 := (job 120).block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_1 :=
  pointPaid ctx.row (job 120) s120_1 ⟨(53/1300),(5/16),(233530744679027803/250000000000000000),47291,2⟩ ⟨(53/1300),(129/80),(117196811454696899/500000000000000000),(21485123375574175381/1000000000000000000),(449711055528555061/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_2 := (job 120).block.steps[2]'(by decide +kernel)
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_2 :=
  pointPaid ctx.row (job 120) s120_2 ⟨(38496888333333333333333412897/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),38799,2⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(129/80),(23503758536457541/100000000000000000),(4369507528409443629/200000000000000000),(93223183394974427/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 120).block.steps, PrimeHeightJob r (job 120) s := by
  intro s hs
  change s ∈ [s120_0,s120_1,s120_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
def s121_0 := (job 121).block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_0 :=
  pointPaid ctx.row (job 121) s121_0 ⟨(411/10400),(5/16),(233530744679027803/250000000000000000),34325,2⟩ ⟨(411/10400),(129/80),(23550537585216319/100000000000000000),(22078060698063307203/1000000000000000000),(476839535030952589/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_1 := (job 121).block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_1 :=
  pointPaid ctx.row (job 121) s121_1 ⟨(199/5200),(5/16),(233530744679027803/250000000000000000),24914,2⟩ ⟨(199/5200),(129/80),(237039899121477357/1000000000000000000),(1419040882037271929/62500000000000000),(126812928096598483/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_2 := (job 121).block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_2 :=
  pointPaid ctx.row (job 121) s121_2 ⟨(8964611666666666666666685443/240622720000000000000000416000),(5/16),(233530744679027803/250000000000000000),19214,2⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(641/400),(119351979715252287/500000000000000000),(1453668457272311763/62500000000000000),(535822938162644127/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 121).block.steps, PrimeHeightJob r (job 121) s := by
  intro s hs
  change s ∈ [s121_0,s121_1,s121_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
def s122_0 := (job 122).block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_0 :=
  pointPaid ctx.row (job 122) s122_0 ⟨(77/2080),(5/16),(233530744679027803/250000000000000000),18083,2⟩ ⟨(77/2080),(641/400),(29894942665205413/125000000000000000),(23387424359806528613/1000000000000000000),(542733826804911577/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s122_1 := (job 122).block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_1 :=
  pointPaid ctx.row (job 122) s122_1 ⟨(5214642407407407407407418369/142591241481481481481481728000),(5/16),(233530744679027803/250000000000000000),16118,2⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(641/400),(240104020382623357/1000000000000000000),(11817716822511974413/500000000000000000),(556354938906346123/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 122).block.steps, PrimeHeightJob r (job 122) s := by
  intro s hs
  change s ∈ [s122_0,s122_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
def s123_0 := (job 123).block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 123) s123_0 :=
  pointPaid ctx.row (job 123) s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(5/16),(233530744679027803/250000000000000000),13521,2⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(641/400),(241776438860754737/1000000000000000000),(24024577535711949069/1000000000000000000),(578601863016030123/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 123).block.steps, PrimeHeightJob r (job 123) s := by
  intro s hs
  change s ∈ [s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s123_0_paid pe
def s124_0 := (job 124).block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_0 :=
  pointPaid ctx.row (job 124) s124_0 ⟨(93/2600),(5/16),(233530744679027803/250000000000000000),13125,2⟩ ⟨(93/2600),(641/400),(30261254471149221/125000000000000000),(24091728713537577541/1000000000000000000),(145638994968902271/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s124_1 := (job 124).block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_1 :=
  pointPaid ctx.row (job 124) s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),11342,2⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(641/400),(243775581859277237/1000000000000000000),(24426749997346979573/1000000000000000000),(602836006563759157/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 124).block.steps, PrimeHeightJob r (job 124) s := by
  intro s hs
  change s ∈ [s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
def s125_0 := (job 125).block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_0 :=
  pointPaid ctx.row (job 125) s125_0 ⟨(359/10400),(3/8),(1058500008306337343/1000000000000000000),10140,2⟩ ⟨(359/10400),(333/200),(157453332956223291/500000000000000000),(2470243229256511989/100000000000000000),(397708275815839111/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s125_1 := (job 125).block.steps[1]'(by decide +kernel)
theorem s125_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_1 :=
  pointPaid ctx.row (job 125) s125_1 ⟨(11073335000000000000000023549/320830293333333333333333888000),(3/8),(1058500008306337343/1000000000000000000),10128,2⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(333/200),(78731961733133717/250000000000000000),(1544077962797761449/62500000000000000),(19891225368052563/25000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 125).block.steps, PrimeHeightJob r (job 125) s := by
  intro s hs
  change s ∈ [s125_0,s125_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s125_0_paid pe
  · exact s125_1_paid pe
def s126_0 := (job 126).block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 126) s126_0 :=
  pointPaid ctx.row (job 126) s126_0 ⟨(130241578333333333333333611463/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),7982,2⟩ ⟨(130241578333333333333333611463/3849963520000000000000006656000),(127/80),(124511592555757687/500000000000000000),(790851416628907103/31250000000000000),(660578444333140279/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 126).block.steps, PrimeHeightJob r (job 126) s := by
  intro s hs
  change s ∈ [s126_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s126_0_paid pe
def slots : List ℕ := [50, 51, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact p125 pe
  · exact p126 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row4.Point0

namespace K1Next.SmoothPrices.Row5.Point0
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s50_0 := (job 50).block.steps[0]'(by decide +kernel)
theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_0 :=
  absEntry pe ctx (job 50) s50_0 PairBank.p050 (18321606555555555555555587329/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(41969554849931561/125000000000000000),(512530420550296883/500000000000000000),(149980823732158919/250000000000000000),(1473859276297558823/500000000000000000),(9809991618803147/500000000000000000)⟩ ⟨(18321606555555555555555587329/53471715555555555555555648000),0,(300386765161800443/200000000000000000),1000000,12⟩ PairBank.p050_check rfl (PairBank.p050_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := (job 50).block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_1 :=
  absEntry pe ctx (job 50) s50_1 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(43932511405373691/500000000000000000),(2967451910267008917/1000000000000000000),(2912094370546277/1000000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(143698077273022257/250000000000000000),1000000,12⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_2 := (job 50).block.steps[2]'(by decide +kernel)
theorem s50_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_2 :=
  absEntry pe ctx (job 50) s50_2 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(205819681752259739/1000000000000000000),(2967451910267008917/1000000000000000000),(6821444044570021/1000000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(21993097284022689/25000000000000000),1000000,12⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p50 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 50).block.steps, PrimeHeightJob r (job 50) s := by
  intro s hs
  change s ∈ [s50_0,s50_1,s50_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s50_0_paid pe
  · exact s50_1_paid pe
  · exact s50_2_paid pe
def s51_0 := (job 51).block.steps[0]'(by decide +kernel)
theorem s51_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_0 :=
  absEntry pe ctx (job 51) s51_0 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(24036271983377/1250000000000000),(743767873287614827/250000000000000000),(250215571143/390625000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(268894230394484801/1000000000000000000),1000000,12⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := (job 51).block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_1 :=
  absEntry pe ctx (job 51) s51_1 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(78314653889772183/1000000000000000000),(743767873287614827/250000000000000000),(2608796687332887/1000000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(542655803389163721/1000000000000000000),1000000,12⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := (job 51).block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_2 :=
  absEntry pe ctx (job 51) s51_2 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(170134203080236953/500000000000000000),(743767873287614827/250000000000000000),(2833732407363091/250000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(1131133198082190699/1000000000000000000),1000000,12⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_3 := (job 51).block.steps[3]'(by decide +kernel)
theorem s51_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_3 :=
  absEntry pe ctx (job 51) s51_3 PairBank.p053 (40332636333333333333333403309/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(330859673664084163/1000000000000000000),(16972736806100457/15625000000000000),(38560959199456029/250000000000000000),(149451393420984963/50000000000000000),(2593187531983409/500000000000000000)⟩ ⟨(40332636333333333333333403309/120311360000000000000000208000),0,(47602558849245389/62500000000000000),1000000,11⟩ PairBank.p053_check rfl (PairBank.p053_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_4 := (job 51).block.steps[4]'(by decide +kernel)
theorem s51_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_4 :=
  absEntry pe ctx (job 51) s51_4 PairBank.p119 (40101268333333333333333402909/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(164625192615275127/500000000000000000),(43790784231112349/40000000000000000),(66473304047217703/1000000000000000000),(3003213803084890209/1000000000000000000),(282045802247039/125000000000000000)⟩ ⟨(40101268333333333333333402909/120311360000000000000000208000),0,(500000000000000009/1000000000000000000),1000000,11⟩ PairBank.p119_check rfl (PairBank.p119_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p51 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 51).block.steps, PrimeHeightJob r (job 51) s := by
  intro s hs
  change s ∈ [s51_0,s51_1,s51_2,s51_3,s51_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s51_0_paid pe
  · exact s51_1_paid pe
  · exact s51_2_paid pe
  · exact s51_3_paid pe
  · exact s51_4_paid pe
def s115_0 := (job 115).block.steps[0]'(by decide +kernel)
theorem s115_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_0 :=
  pointPaid ctx.row (job 115) s115_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),15928013,2⟩ ⟨(303/5200),(649/400),(231467492567737349/1000000000000000000),(3135204353857645929/200000000000000000),(212396007583778153/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_1 := (job 115).block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_1 :=
  pointPaid ctx.row (job 115) s115_1 ⟨(593/10400),(5/16),(233530744679027803/250000000000000000),11234949,2⟩ ⟨(593/10400),(649/400),(1808368163956017/7812500000000000),(3997333297051660567/250000000000000000),(55233702391275341/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_2 := (job 115).block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_2 :=
  pointPaid ctx.row (job 115) s115_2 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),7924660,2⟩ ⟨(29/520),(649/400),(231476274769957031/1000000000000000000),(16315424128835207553/1000000000000000000),(57500108958703843/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_3 := (job 115).block.steps[3]'(by decide +kernel)
theorem s115_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_3 :=
  pointPaid ctx.row (job 115) s115_3 ⟨(567/10400),(5/16),(233530744679027803/250000000000000000),5589721,2⟩ ⟨(567/10400),(649/400),(57870893946866109/250000000000000000),(8327546378310964981/500000000000000000),(14977357510626849/62500000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_4 := (job 115).block.steps[4]'(by decide +kernel)
theorem s115_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_4 :=
  pointPaid ctx.row (job 115) s115_4 ⟨(1988042179487179487179491097/37018880000000000000000064000),(5/16),(233530744679027803/250000000000000000),4451029,2⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(649/400),(231489915046632349/1000000000000000000),(105528101064250821/6250000000000000),(60121820743863/244140625000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 115).block.steps, PrimeHeightJob r (job 115) s := by
  intro s hs
  change s ∈ [s115_0,s115_1,s115_2,s115_3,s115_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
  · exact s115_3_paid pe
  · exact s115_4_paid pe
def s116_0 := (job 116).block.steps[0]'(by decide +kernel)
theorem s116_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_0 :=
  pointPaid ctx.row (job 116) s116_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),3942753,2⟩ ⟨(277/5200),(649/400),(1851951413760233/8000000000000000),(8504602558906964627/500000000000000000),(249896621161208557/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_1 := (job 116).block.steps[1]'(by decide +kernel)
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_1 :=
  pointPaid ctx.row (job 116) s116_1 ⟨(541/10400),(5/16),(233530744679027803/250000000000000000),2781052,2⟩ ⟨(541/10400),(649/400),(115754300847328393/500000000000000000),(8689351256229389409/500000000000000000),(260833047628350869/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_2 := (job 116).block.steps[2]'(by decide +kernel)
theorem s116_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_2 :=
  pointPaid ctx.row (job 116) s116_2 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),2070240,2⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(649/400),(231525702885057763/1000000000000000000),(8851959830382222447/500000000000000000),(270656166414191591/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 116).block.steps, PrimeHeightJob r (job 116) s := by
  intro s hs
  change s ∈ [s116_0,s116_1,s116_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
def s117_0 := (job 117).block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_0 :=
  pointPaid ctx.row (job 117) s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),1961637,2⟩ ⟨(33/650),(649/400),(115764703609975521/500000000000000000),(8882304924872267739/500000000000000000),(272509884739393559/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_1 := (job 117).block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_1 :=
  pointPaid ctx.row (job 117) s117_1 ⟨(103/2080),(5/16),(233530744679027803/250000000000000000),1383656,2⟩ ⟨(103/2080),(649/400),(1852471237484071/8000000000000000),(18168045141841230579/1000000000000000000),(35624786380008499/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_2 := (job 117).block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_2 :=
  pointPaid ctx.row (job 117) s117_2 ⟨(251/5200),(5/16),(233530744679027803/250000000000000000),975972,2⟩ ⟨(251/5200),(649/400),(115800363010983977/500000000000000000),(4647557580359402683/250000000000000000),(298379367603639927/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_3 := (job 117).block.steps[3]'(by decide +kernel)
theorem s117_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_3 :=
  pointPaid ctx.row (job 117) s117_3 ⟨(39199504504504504504504583/812914594594594594594596000),(5/16),(233530744679027803/250000000000000000),962899,2⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(649/400),(9264106125947973/40000000000000000),(1162933439787134831/62500000000000000),(298915467889200893/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 117).block.steps, PrimeHeightJob r (job 117) s := by
  intro s hs
  change s ∈ [s117_0,s117_1,s117_2,s117_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
  · exact s117_3_paid pe
def s118_0 := (job 118).block.steps[0]'(by decide +kernel)
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_0 :=
  pointPaid ctx.row (job 118) s118_0 ⟨(489/10400),(5/16),(233530744679027803/250000000000000000),688410,2⟩ ⟨(489/10400),(649/400),(231660020959827439/1000000000000000000),(9516251801706965521/500000000000000000),(62549269083935951/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_1 := (job 118).block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_1 :=
  pointPaid ctx.row (job 118) s118_1 ⟨(119/2600),(5/16),(233530744679027803/250000000000000000),485575,2⟩ ⟨(119/2600),(649/400),(231744093446841577/1000000000000000000),(3899266730813895617/200000000000000000),(164103754663809609/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_2 := (job 118).block.steps[2]'(by decide +kernel)
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_2 :=
  pointPaid ctx.row (job 118) s118_2 ⟨(43773771666666666666666755147/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),447859,2⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(649/400),(231768124651332417/1000000000000000000),(4901755248321828629/250000000000000000),(66391631834022741/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 118).block.steps, PrimeHeightJob r (job 118) s := by
  intro s hs
  change s ∈ [s118_0,s118_1,s118_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
def s119_0 := (job 119).block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_0 :=
  pointPaid ctx.row (job 119) s119_0 ⟨(463/10400),(5/16),(233530744679027803/250000000000000000),342504,2⟩ ⟨(463/10400),(649/400),(23186330168630401/100000000000000000),(3996667176792667789/200000000000000000),(21555635741810997/62500000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_1 := (job 119).block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_1 :=
  pointPaid ctx.row (job 119) s119_1 ⟨(9/208),(5/16),(233530744679027803/250000000000000000),241588,2⟩ ⟨(9/208),(649/400),(232032339447933699/1000000000000000000),(10247645622602023021/500000000000000000),(45368272570070069/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_2 := (job 119).block.steps[2]'(by decide +kernel)
theorem s119_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_2 :=
  pointPaid ctx.row (job 119) s119_2 ⟨(2285296111111111111111115779/53471715555555555555555648000),(5/16),(233530744679027803/250000000000000000),208306,2⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(649/400),(23212401987649877/100000000000000000),(5180179659455657943/250000000000000000),(74214570791577671/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 119).block.steps, PrimeHeightJob r (job 119) s := by
  intro s hs
  change s ∈ [s119_0,s119_1,s119_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
def s120_0 := (job 120).block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_0 :=
  pointPaid ctx.row (job 120) s120_0 ⟨(437/10400),(5/16),(233530744679027803/250000000000000000),170406,2⟩ ⟨(437/10400),(649/400),(116136028409359889/500000000000000000),(5258541998532333411/250000000000000000),(4781995918531837/12500000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_1 := (job 120).block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_1 :=
  pointPaid ctx.row (job 120) s120_1 ⟨(53/1300),(5/16),(233530744679027803/250000000000000000),120197,2⟩ ⟨(53/1300),(649/400),(58153012374321901/250000000000000000),(4320429395978089041/200000000000000000),(2524738565609/6250000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_2 := (job 120).block.steps[2]'(by decide +kernel)
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_2 :=
  pointPaid ctx.row (job 120) s120_2 ⟨(38496888333333333333333412897/962490880000000000000001664000),(3/8),(1058500008306337343/1000000000000000000),103134,2⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(337/200),(74731251806038291/250000000000000000),(21866364107363914727/1000000000000000000),(531558118906703049/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 120).block.steps, PrimeHeightJob r (job 120) s := by
  intro s hs
  change s ∈ [s120_0,s120_1,s120_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
def s121_0 := (job 121).block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_0 :=
  pointPaid ctx.row (job 121) s121_0 ⟨(411/10400),(5/16),(233530744679027803/250000000000000000),84782,2⟩ ⟨(411/10400),(129/80),(116547169163906927/500000000000000000),(22218441003535439473/1000000000000000000),(53513100800466789/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_1 := (job 121).block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_1 :=
  pointPaid ctx.row (job 121) s121_1 ⟨(199/5200),(5/16),(233530744679027803/250000000000000000),59801,2⟩ ⟨(199/5200),(129/80),(11688933781403633/50000000000000000),(285664281269446173/12500000000000000),(90815756033108323/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_2 := (job 121).block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_2 :=
  pointPaid ctx.row (job 121) s121_2 ⟨(8964611666666666666666685443/240622720000000000000000416000),(5/16),(233530744679027803/250000000000000000),45063,2⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(129/80),(58634759961518277/250000000000000000),(1462182936286581213/62500000000000000),(119316144695425287/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 121).block.steps, PrimeHeightJob r (job 121) s := by
  intro s hs
  change s ∈ [s121_0,s121_1,s121_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
def s122_0 := (job 122).block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_0 :=
  pointPaid ctx.row (job 122) s122_0 ⟨(77/2080),(5/16),(233530744679027803/250000000000000000),42181,2⟩ ⟨(77/2080),(129/80),(234749982066856017/1000000000000000000),(11762586327694925433/500000000000000000),(241495879192632009/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s122_1 := (job 122).block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_1 :=
  pointPaid ctx.row (job 122) s122_1 ⟨(5214642407407407407407418369/142591241481481481481481728000),(5/16),(233530744679027803/250000000000000000),37214,2⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(129/80),(235190410046129263/1000000000000000000),(4755225538124498143/200000000000000000),(247103226352085847/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 122).block.steps, PrimeHeightJob r (job 122) s := by
  intro s hs
  change s ∈ [s122_0,s122_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
def s123_0 := (job 123).block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 123) s123_0 :=
  pointPaid ctx.row (job 123) s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(5/16),(233530744679027803/250000000000000000),30732,2⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(129/80),(235979975583836381/1000000000000000000),(1510622303902596141/62500000000000000),(102462801244200301/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 123).block.steps, PrimeHeightJob r (job 123) s := by
  intro s hs
  change s ∈ [s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s123_0_paid pe
def s124_0 := (job 124).block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_0 :=
  pointPaid ctx.row (job 124) s124_0 ⟨(93/2600),(5/16),(233530744679027803/250000000000000000),29753,2⟩ ⟨(93/2600),(129/80),(236129227989234039/1000000000000000000),(6059481087324176051/250000000000000000),(515505314538728059/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s124_1 := (job 124).block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_1 :=
  pointPaid ctx.row (job 124) s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),25380,2⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(129/80),(47387406490163903/200000000000000000),(2457705260139905153/100000000000000000),(1038559585290461/1953125000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 124).block.steps, PrimeHeightJob r (job 124) s := by
  intro s hs
  change s ∈ [s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
def s125_0 := (job 125).block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_0 :=
  pointPaid ctx.row (job 125) s125_0 ⟨(359/10400),(5/16),(233530744679027803/250000000000000000),20986,2⟩ ⟨(359/10400),(129/80),(238089366899128517/1000000000000000000),(24995214496884105749/1000000000000000000),(276267226268201471/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s125_1 := (job 125).block.steps[1]'(by decide +kernel)
theorem s125_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_1 :=
  pointPaid ctx.row (job 125) s125_1 ⟨(11073335000000000000000023549/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),20959,2⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(129/80),(47619589637776487/200000000000000000),(24998096739904595787/1000000000000000000),(69085112664214297/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 125).block.steps, PrimeHeightJob r (job 125) s := by
  intro s hs
  change s ∈ [s125_0,s125_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s125_0_paid pe
  · exact s125_1_paid pe
def s126_0 := (job 126).block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 126) s126_0 :=
  pointPaid ctx.row (job 126) s126_0 ⟨(130241578333333333333333611463/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),17309,2⟩ ⟨(130241578333333333333333611463/3849963520000000000000006656000),(641/400),(239505824111439911/1000000000000000000),(25455855394691876431/1000000000000000000),(72049734768987043/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 126).block.steps, PrimeHeightJob r (job 126) s := by
  intro s hs
  change s ∈ [s126_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s126_0_paid pe
def slots : List ℕ := [50, 51, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact p125 pe
  · exact p126 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row5.Point0
