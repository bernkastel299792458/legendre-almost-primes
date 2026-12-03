import SmoothPrices.S8Plan325
import SmoothPrices.PointGroups
import SmoothPrices.PairBank048
import SmoothPrices.PairBank108
namespace K1Next.SmoothPrices.S8Row325.Point0
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s50_0 := (job 50).block.steps[0]'(by decide +kernel)
theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_0 := 
  absEntry pe ctx (job 50) s50_0 PairBank.p050 (18321606555555555555555587329/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(41969554849931561/125000000000000000),(512530420550296883/500000000000000000),(248608933785581967/1000000000000000000),(585529121363807003/200000000000000000),(820779772150011/62500000000000000)⟩ ⟨(18321606555555555555555587329/53471715555555555555555648000),0,(967338517261867131/1000000000000000000),1000000,7⟩ PairBank.p050_check rfl (PairBank.p050_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := (job 50).block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_1 := 
  absEntry pe ctx (job 50) s50_1 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(3925716338722767/50000000000000000),(589372731505892429/200000000000000000),(4201940384826377/1000000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(108723785856514313/200000000000000000),1000000,7⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_2 := (job 50).block.steps[2]'(by decide +kernel)
theorem s50_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 50) s50_2 := 
  absEntry pe ctx (job 50) s50_2 PairBank.p051 (18167361222222222222222253729/53471715555555555555555648000) (25000423860053009/25000000000000000) ⟨(333457890849482347/1000000000000000000),(103757335142800053/100000000000000000),(13084328432019889/100000000000000000),(589372731505892429/200000000000000000),(7002488629212061/1000000000000000000)⟩ ⟨(18167361222222222222222253729/53471715555555555555555648000),0,(701771672606363049/1000000000000000000),1000000,7⟩ PairBank.p051_check rfl (PairBank.p051_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p50 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 50).block.steps,PrimeHeightJob r (job 50) s := by
  intro s hs
  change s ∈ [s50_0,s50_1,s50_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s50_0_paid pe
  · exact s50_1_paid pe
  · exact s50_2_paid pe
def s51_0 := (job 51).block.steps[0]'(by decide +kernel)
theorem s51_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_0 := 
  absEntry pe ctx (job 51) s51_0 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(15674521505503153/500000000000000000),(738395363339113389/250000000000000000),(842648428829431/500000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(171752182098254039/500000000000000000),1000000,7⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := (job 51).block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_1 := 
  absEntry pe ctx (job 51) s51_1 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(14655313425440721/200000000000000000),(738395363339113389/250000000000000000),(3939283514209601/1000000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(13129333545491759/25000000000000000),1000000,7⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := (job 51).block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_2 := 
  absEntry pe ctx (job 51) s51_2 PairBank.p052 (40564004333333333333333403709/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(332457930314381011/1000000000000000000),(107778940824717251/100000000000000000),(44227488705026769/250000000000000000),(738395363339113389/250000000000000000),(4755261441987589/500000000000000000)⟩ ⟨(40564004333333333333333403709/120311360000000000000000208000),0,(408005723474912171/500000000000000000),1000000,7⟩ PairBank.p052_check rfl (PairBank.p052_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_3 := (job 51).block.steps[3]'(by decide +kernel)
theorem s51_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_3 := 
  absEntry pe ctx (job 51) s51_3 PairBank.p053 (40332636333333333333333403309/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(330859673664084163/1000000000000000000),(16972736806100457/15625000000000000),(110061673108009669/1000000000000000000),(1483583666282367743/500000000000000000),(746407487059459/125000000000000000)⟩ ⟨(40332636333333333333333403309/120311360000000000000000208000),0,(643632803758555003/1000000000000000000),1000000,7⟩ PairBank.p053_check rfl (PairBank.p053_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_4 := (job 51).block.steps[4]'(by decide +kernel)
theorem s51_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 51) s51_4 := 
  absEntry pe ctx (job 51) s51_4 PairBank.p119 (40101268333333333333333402909/120311360000000000000000208000) (25000423860053009/25000000000000000) ⟨(164625192615275127/500000000000000000),(43790784231112349/40000000000000000),(3321006934958587/50000000000000000),(2980974346509146499/1000000000000000000),(3637085221799613/1000000000000000000)⟩ ⟨(40101268333333333333333402909/120311360000000000000000208000),0,(500000000000000009/1000000000000000000),1000000,7⟩ PairBank.p119_check rfl (PairBank.p119_gram pe) rfl
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem p51 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 51).block.steps,PrimeHeightJob r (job 51) s := by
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
  pointPaid ctx.row (job 115) s115_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),25848,2⟩ ⟨(303/5200),(129/80),(14802341953228367/62500000000000000),(14833139799060938053/1000000000000000000),(31789538414396493/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_1 := (job 115).block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_1 := 
  pointPaid ctx.row (job 115) s115_1 ⟨(593/10400),(5/16),(233530744679027803/250000000000000000),20925,2⟩ ⟨(593/10400),(129/80),(238108785904636227/1000000000000000000),(3778340770843246441/250000000000000000),(165859341625383741/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_2 := (job 115).block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_2 := 
  pointPaid ctx.row (job 115) s115_2 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),16940,2⟩ ⟨(29/520),(641/400),(23968211499355309/100000000000000000),(15417851051733939739/1000000000000000000),(173721888395655361/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_3 := (job 115).block.steps[3]'(by decide +kernel)
theorem s115_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_3 := 
  pointPaid ctx.row (job 115) s115_3 ⟨(567/10400),(5/16),(233530744679027803/250000000000000000),13714,2⟩ ⟨(567/10400),(641/400),(241630210279823469/1000000000000000000),(15720827778099820301/1000000000000000000),(364083368185269549/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s115_4 := (job 115).block.steps[4]'(by decide +kernel)
theorem s115_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 115) s115_4 := 
  pointPaid ctx.row (job 115) s115_4 ⟨(1988042179487179487179491097/37018880000000000000000064000),(5/16),(233530744679027803/250000000000000000),11948,2⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(641/400),(243145815847361369/1000000000000000000),(3981264635534694063/250000000000000000),(75177628357390831/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 115).block.steps,PrimeHeightJob r (job 115) s := by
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
  pointPaid ctx.row (job 116) s116_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),11103,2⟩ ⟨(277/5200),(641/400),(244043021029339643/1000000000000000000),(16035950804162724693/1000000000000000000),(191257331923360821/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_1 := (job 116).block.steps[1]'(by decide +kernel)
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_1 := 
  pointPaid ctx.row (job 116) s116_1 ⟨(541/10400),(5/16),(233530744679027803/250000000000000000),8988,2⟩ ⟨(541/10400),(127/80),(61759038192673103/250000000000000000),(1638678311309836439/100000000000000000),(20213590326793117/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s116_2 := (job 116).block.steps[2]'(by decide +kernel)
theorem s116_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 116) s116_2 := 
  pointPaid ctx.row (job 116) s116_2 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),7518,2⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(127/80),(15632571655036001/62500000000000000),(333512531276442383/20000000000000000),(105945755747927403/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 116).block.steps,PrimeHeightJob r (job 116) s := by
  intro s hs
  change s ∈ [s116_0,s116_1,s116_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
def s117_0 := (job 117).block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_0 := 
  pointPaid ctx.row (job 117) s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),7277,2⟩ ⟨(33/650),(127/80),(250747396295183621/1000000000000000000),(8364730333773049511/500000000000000000),(213786912920966091/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_1 := (job 117).block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_1 := 
  pointPaid ctx.row (job 117) s117_1 ⟨(103/2080),(5/16),(233530744679027803/250000000000000000),5891,2⟩ ⟨(103/2080),(127/80),(51071952248606327/200000000000000000),(8543388179416967553/500000000000000000),(454112983720441001/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_2 := (job 117).block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_2 := 
  pointPaid ctx.row (job 117) s117_2 ⟨(251/5200),(3/8),(1058500008306337343/1000000000000000000),5077,1⟩ ⟨(251/5200),(33/20),(83208864828768309/250000000000000000),(8676136195847975667/500000000000000000),(304990281725464023/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s117_3 := (job 117).block.steps[3]'(by decide +kernel)
theorem s117_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 117) s117_3 := 
  pointPaid ctx.row (job 117) s117_3 ⟨(39199504504504504504504583/812914594594594594594596000),(3/8),(1058500008306337343/1000000000000000000),5035,1⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(33/20),(66627778139255511/200000000000000000),(8683412758359070109/500000000000000000),(122310811260784549/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 117).block.steps,PrimeHeightJob r (job 117) s := by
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
  pointPaid ctx.row (job 118) s118_0 ⟨(489/10400),(5/16),(233530744679027803/250000000000000000),3861,1⟩ ⟨(489/10400),(613/400),(10727417542992421/40000000000000000),(8974600475509237811/500000000000000000),(263091066727036251/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_1 := (job 118).block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_1 := 
  pointPaid ctx.row (job 118) s118_1 ⟨(119/2600),(5/16),(233530744679027803/250000000000000000),3125,1⟩ ⟨(119/2600),(613/400),(34638816617565337/125000000000000000),(4590290291332923641/250000000000000000),(284381205159540559/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s118_2 := (job 118).block.steps[2]'(by decide +kernel)
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 118) s118_2 := 
  pointPaid ctx.row (job 118) s118_2 ⟨(43773771666666666666666755147/962490880000000000000001664000),(5/16),(233530744679027803/250000000000000000),2976,1⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(613/400),(11178857200871507/40000000000000000),(18459301785466523251/1000000000000000000),(289857020802626809/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 118).block.steps,PrimeHeightJob r (job 118) s := by
  intro s hs
  change s ∈ [s118_0,s118_1,s118_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
def s119_0 := (job 119).block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_0 := 
  pointPaid ctx.row (job 119) s119_0 ⟨(463/10400),(5/16),(233530744679027803/250000000000000000),2530,1⟩ ⟨(463/10400),(613/400),(144130360157699677/500000000000000000),(18792475760499341709/1000000000000000000),(154892971842779189/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_1 := (job 119).block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_1 := 
  pointPaid ctx.row (job 119) s119_1 ⟨(9/208),(1/4),(412180317675032041/500000000000000000),1924,1⟩ ⟨(9/208),(147/100),(239125722799950501/1000000000000000000),(3875350370981038747/200000000000000000),(136625897968580689/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s119_2 := (job 119).block.steps[2]'(by decide +kernel)
theorem s119_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 119) s119_2 := 
  pointPaid ctx.row (job 119) s119_2 ⟨(2285296111111111111111115779/53471715555555555555555648000),(1/4),(412180317675032041/500000000000000000),1759,1⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(147/100),(61235941992623103/250000000000000000),(9789062102164403853/500000000000000000),(571414068148209477/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 119).block.steps,PrimeHeightJob r (job 119) s := by
  intro s hs
  change s ∈ [s119_0,s119_1,s119_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
def s120_0 := (job 120).block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_0 := 
  pointPaid ctx.row (job 120) s120_0 ⟨(437/10400),(1/4),(412180317675032041/500000000000000000),1558,1⟩ ⟨(437/10400),(147/100),(63447756991881597/250000000000000000),(19857724607559858739/1000000000000000000),(304481553001396889/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_1 := (job 120).block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_1 := 
  pointPaid ctx.row (job 120) s120_1 ⟨(53/1300),(1/4),(412180317675032041/500000000000000000),1261,1⟩ ⟨(53/1300),(147/100),(136193279940621501/500000000000000000),(20363182700304962573/1000000000000000000),(687030728117853249/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s120_2 := (job 120).block.steps[2]'(by decide +kernel)
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 120) s120_2 := 
  pointPaid ctx.row (job 120) s120_2 ⟨(38496888333333333333333412897/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),1107,1⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(147/100),(11450531633135179/40000000000000000),(10344224294182314931/500000000000000000),(29804368655571033/40000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 120).block.steps,PrimeHeightJob r (job 120) s := by
  intro s hs
  change s ∈ [s120_0,s120_1,s120_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
def s121_0 := (job 121).block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_0 := 
  pointPaid ctx.row (job 121) s121_0 ⟨(411/10400),(1/4),(412180317675032041/500000000000000000),1021,1⟩ ⟨(411/10400),(147/100),(295985034066337833/1000000000000000000),(5223761179168963249/250000000000000000),(157152321789284663/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_1 := (job 121).block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_1 := 
  pointPaid ctx.row (job 121) s121_1 ⟨(199/5200),(3/16),(727495707309100677/1000000000000000000),776,1⟩ ⟨(199/5200),(563/400),(262271675682485937/1000000000000000000),(2161989795918367347/100000000000000000),(745509716128937199/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s121_2 := (job 121).block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 121) s121_2 := 
  pointPaid ctx.row (job 121) s121_2 ⟨(8964611666666666666666685443/240622720000000000000000416000),(3/16),(727495707309100677/1000000000000000000),654,1⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(563/400),(144029628080572113/500000000000000000),(4420833405668154559/200000000000000000),(171124101391133899/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 121).block.steps,PrimeHeightJob r (job 121) s := by
  intro s hs
  change s ∈ [s121_0,s121_1,s121_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
def s122_0 := (job 122).block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_0 := 
  pointPaid ctx.row (job 122) s122_0 ⟨(77/2080),(3/16),(727495707309100677/1000000000000000000),628,1⟩ ⟨(77/2080),(563/400),(295010409739271029/1000000000000000000),(1111020073740270381/50000000000000000),(110679639864989159/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s122_1 := (job 122).block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 122) s122_1 := 
  pointPaid ctx.row (job 122) s122_1 ⟨(5214642407407407407407418369/142591241481481481481481728000),(3/16),(727495707309100677/1000000000000000000),582,1⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(563/400),(309028826681490707/1000000000000000000),(561103969250631599/25000000000000000),(473070541571074337/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 122).block.steps,PrimeHeightJob r (job 122) s := by
  intro s hs
  change s ∈ [s122_0,s122_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
def s123_0 := (job 123).block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 123) s123_0 := 
  pointPaid ctx.row (job 123) s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(3/16),(727495707309100677/1000000000000000000),519,1⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(563/400),(166421742719790933/500000000000000000),(911790918293889801/40000000000000000),(210177830728890229/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 123).block.steps,PrimeHeightJob r (job 123) s := by
  intro s hs
  change s ∈ [s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s123_0_paid pe
def s124_0 := (job 124).block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_0 := 
  pointPaid ctx.row (job 124) s124_0 ⟨(93/2600),(3/16),(727495707309100677/1000000000000000000),509,1⟩ ⟨(93/2600),(563/400),(337243851485194243/1000000000000000000),(2285521658520141581/100000000000000000),(214078527360515887/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s124_1 := (job 124).block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 124) s124_1 := 
  pointPaid ctx.row (job 124) s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),523,1⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(613/400),(545952535110829369/1000000000000000000),(4556484378462722503/200000000000000000),(13756091975111701/8000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 124).block.steps,PrimeHeightJob r (job 124) s := by
  intro s hs
  change s ∈ [s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
def s125_0 := (job 125).block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_0 := 
  pointPaid ctx.row (job 125) s125_0 ⟨(359/10400),(7/16),(599718823491774483/500000000000000000),529,1⟩ ⟨(359/10400),(663/400),(893314823476967339/1000000000000000000),(22767692814382858361/1000000000000000000),(2806073232966484527/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s125_1 := (job 125).block.steps[1]'(by decide +kernel)
theorem s125_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 125) s125_1 := 
  pointPaid ctx.row (job 125) s125_1 ⟨(11073335000000000000000023549/320830293333333333333333888000),(7/16),(599718823491774483/500000000000000000),528,1⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(663/400),(89443739005743573/100000000000000000),(227700842045744881/10000000000000000),(2810184275773909891/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 125).block.steps,PrimeHeightJob r (job 125) s := by
  intro s hs
  change s ∈ [s125_0,s125_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s125_0_paid pe
  · exact s125_1_paid pe
def s126_0 := (job 126).block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 126) s126_0 := 
  pointPaid ctx.row (job 126) s126_0 ⟨(130241578333333333333333611463/3849963520000000000000006656000),(1/2),(679570457114761311/500000000000000000),501,1⟩ ⟨(130241578333333333333333611463/3849963520000000000000006656000),(43/25),(1189888733029479879/1000000000000000000),(1147144016734185519/50000000000000000),(758448455698962691/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 126).block.steps,PrimeHeightJob r (job 126) s := by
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
end K1Next.SmoothPrices.S8Row325.Point0
