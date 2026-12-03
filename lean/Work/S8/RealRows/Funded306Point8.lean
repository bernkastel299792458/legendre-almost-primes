import S8.RealRows.Funded306
import RowWheel
namespace ClosedCusp.Funded306.Point8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s117_0 := job117.block.steps[0]'(by decide +kernel)
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 :=
  pointPaid context.row job117 s117_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),(4406),(1)⟩ ⟨(33/650),(613/400),(65884595679109821/250000000000000000),(16711990111248454883/1000000000000000000),(96434505914000847/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s117_1 := job117.block.steps[1]'(by decide +kernel)
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 :=
  pointPaid context.row job117 s117_1 ⟨(103/2080),(5/16),(233530744679027803/250000000000000000),(3611),(1)⟩ ⟨(103/2080),(613/400),(33849821116895413/125000000000000000),(17068551950511299079/1000000000000000000),(16144301301898319/31250000000000000)⟩ (by decide +kernel) rfl context.geometry
def s117_2 := job117.block.steps[2]'(by decide +kernel)
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 :=
  pointPaid context.row job117 s117_2 ⟨(251/5200),(5/16),(233530744679027803/250000000000000000),(2960),(1)⟩ ⟨(251/5200),(613/400),(279739520602969347/1000000000000000000),(17440660474716202271/1000000000000000000),(556966354334321921/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s117_3 := job117.block.steps[3]'(by decide +kernel)
theorem s117_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_3 :=
  pointPaid context.row job117 s117_3 ⟨(39199504504504504504504583/812914594594594594594596000),(5/16),(233530744679027803/250000000000000000),(2937),(1)⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(613/400),(140065089175052247/500000000000000000),(3491072460002874199/200000000000000000),(279337856403120099/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job117.block.steps, PrimeHeightJob r job117 s := by
  intro s hs
  change s∈[s117_0,s117_1,s117_2,s117_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
  · exact s117_3_paid pe
#print axioms paid117
def s118_0 := job118.block.steps[0]'(by decide +kernel)
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 :=
  pointPaid context.row job118 s118_0 ⟨(489/10400),(1/4),(412180317675032041/500000000000000000),(2279),(1)⟩ ⟨(489/10400),(147/100),(114787711695330143/500000000000000000),(8973848400371697863/500000000000000000),(774677679276373/1600000000000000)⟩ (by decide +kernel) rfl context.geometry
def s118_1 := job118.block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 :=
  pointPaid context.row job118 s118_1 ⟨(119/2600),(1/4),(412180317675032041/500000000000000000),(1868),(1)⟩ ⟨(119/2600),(147/100),(240979637941430267/1000000000000000000),(9179793590439978273/500000000000000000),(265792698514401901/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s118_2 := job118.block.steps[2]'(by decide +kernel)
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 :=
  pointPaid context.row job118 s118_2 ⟨(43773771666666666666666755147/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),(1784),(1)⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(147/100),(48797925402319511/200000000000000000),(18457710930845879147/1000000000000000000),(108787333577294453/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job118.block.steps, PrimeHeightJob r job118 s := by
  intro s hs
  change s∈[s118_0,s118_1,s118_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
#print axioms paid118
def s119_0 := job119.block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 :=
  pointPaid context.row job119 s119_0 ⟨(463/10400),(1/4),(412180317675032041/500000000000000000),(1531),(1)⟩ ⟨(463/10400),(147/100),(51033321633812759/200000000000000000),(18790826963168867269/1000000000000000000),(58936210468332599/100000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s119_1 := job119.block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 :=
  pointPaid context.row job119 s119_1 ⟨(9/208),(1/4),(412180317675032041/500000000000000000),(1255),(1)⟩ ⟨(9/208),(147/100),(272859162252429879/1000000000000000000),(4810703102761172787/250000000000000000),(660590520956617277/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s119_2 := job119.block.steps[2]'(by decide +kernel)
theorem s119_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 :=
  pointPaid context.row job119 s119_2 ⟨(2285296111111111111111115779/53471715555555555555555648000),(1/4),(412180317675032041/500000000000000000),(1153),(1)⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(147/100),(281701585041246159/1000000000000000000),(4860349048203896823/250000000000000000),(695999136767024401/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job119.block.steps, PrimeHeightJob r job119 s := by
  intro s hs
  change s∈[s119_0,s119_1,s119_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
#print axioms paid119
def s120_0 := job120.block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 :=
  pointPaid context.row job120 s120_0 ⟨(437/10400),(1/4),(412180317675032041/500000000000000000),(1028),(1)⟩ ⟨(437/10400),(147/100),(295127992877727737/1000000000000000000),(19717077439113314861/1000000000000000000),(749776846479642579/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s120_1 := job120.block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 :=
  pointPaid context.row job120 s120_1 ⟨(53/1300),(3/16),(727495707309100677/1000000000000000000),(792),(1)⟩ ⟨(53/1300),(563/400),(25953672972114131/100000000000000000),(5091895149141307623/250000000000000000),(703743294635739977/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s120_2 := job120.block.steps[2]'(by decide +kernel)
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 :=
  pointPaid context.row job120 s120_2 ⟨(38496888333333333333333412897/962490880000000000000001664000),(3/16),(727495707309100677/1000000000000000000),(700),(1)⟩ ⟨(38496888333333333333333412897/962490880000000000000001664000),(563/400),(27716328725773213/100000000000000000),(10346494059818872637/500000000000000000),(387743077120398873/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job120.block.steps, PrimeHeightJob r job120 s := by
  intro s hs
  change s∈[s120_0,s120_1,s120_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
#print axioms paid120
def s121_0 := job121.block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 :=
  pointPaid context.row job121 s121_0 ⟨(411/10400),(3/16),(727495707309100677/1000000000000000000),(649),(1)⟩ ⟨(411/10400),(563/400),(144673848720486891/500000000000000000),(20899675374864739527/1000000000000000000),(165131218549603761/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s121_1 := job121.block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 :=
  pointPaid context.row job121 s121_1 ⟨(199/5200),(3/16),(727495707309100677/1000000000000000000),(532),(1)⟩ ⟨(199/5200),(563/400),(10231369913950197/31250000000000000),(10730158730158730159/500000000000000000),(984480308767014477/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s121_2 := job121.block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 :=
  pointPaid context.row job121 s121_2 ⟨(8964611666666666666666685443/240622720000000000000000416000),(5/16),(233530744679027803/250000000000000000),(513),(1)⟩ ⟨(8964611666666666666666685443/240622720000000000000000416000),(613/400),(553080408022316749/1000000000000000000),(21587115211573455507/1000000000000000000),(5247723879014747/3125000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job121.block.steps, PrimeHeightJob r job121 s := by
  intro s hs
  change s∈[s121_0,s121_1,s121_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
#print axioms paid121
def s122_0 := job122.block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 :=
  pointPaid context.row job122 s122_0 ⟨(77/2080),(3/8),(1058500008306337343/1000000000000000000),(526),(1)⟩ ⟨(77/2080),(319/200),(698348400732804947/1000000000000000000),(21525234835217322083/1000000000000000000),(2106285403602158189/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s122_1 := job122.block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 :=
  pointPaid context.row job122 s122_1 ⟨(5214642407407407407407418369/142591241481481481481481728000),(7/16),(599718823491774483/500000000000000000),(521),(1)⟩ ⟨(5214642407407407407407418369/142591241481481481481481728000),(663/400),(112804104678293477/125000000000000000),(10780913692336262409/500000000000000000),(2728301229116631981/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job122.block.steps, PrimeHeightJob r job122 s := by
  intro s hs
  change s∈[s122_0,s122_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
#print axioms paid122
def s123_0 := job123.block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 :=
  pointPaid context.row job123 s123_0 ⟨(5313727051282051282051293263/148075520000000000000000256000),(9/16),(385027106114753913/250000000000000000),(529),(1)⟩ ⟨(5313727051282051282051293263/148075520000000000000000256000),(713/400),(1472827150898206293/1000000000000000000),(1346037420897788241/62500000000000000),(554227316242677861/125000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job123.block.steps, PrimeHeightJob r job123 s := by
  intro s hs
  change s∈[s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s123_0_paid pe
#print axioms paid123
def s124_0 := job124.block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_0 :=
  pointPaid context.row job124 s124_0 ⟨(93/2600),(9/16),(385027106114753913/250000000000000000),(520),(1)⟩ ⟨(93/2600),(713/400),(372444101471733733/250000000000000000),(10795273075694666241/500000000000000000),(2253512609196899947/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s124_1 := job124.block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_1 :=
  pointPaid context.row job124 s124_1 ⟨(135518461666666666666666953713/3849963520000000000000006656000),(5/8),(1745171478730920719/1000000000000000000),(505),(1)⟩ ⟨(135518461666666666666666953713/3849963520000000000000006656000),(369/200),(1951154217841260069/1000000000000000000),(867357345559845951/40000000000000000),(59474481430379561/10000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
#print axioms paid124
end
end ClosedCusp.Funded306.Point8
