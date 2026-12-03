import CapsGroup113
import RowWheel
import S8.RealRows.Funded290
import S8.RealRows.Sparse290Plan
import SmoothPrices.S8Regular290Front
import SmoothPrices.S8Wheel290
namespace ClosedCusp.Sparse290.Condensed
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
class WheelPrices : Prop where
  j116k0 : PrimeHeightJob r job116 (job116.block.steps[0]'(by decide +kernel))
  j116k1 : PrimeHeightJob r job116 (job116.block.steps[1]'(by decide +kernel))
  j117k0 : PrimeHeightJob r job117 (job117.block.steps[0]'(by decide +kernel))
  j117k1 : PrimeHeightJob r job117 (job117.block.steps[1]'(by decide +kernel))
  j117k2 : PrimeHeightJob r job117 (job117.block.steps[2]'(by decide +kernel))
  j118k1 : PrimeHeightJob r job118 (job118.block.steps[1]'(by decide +kernel))
  j118k2 : PrimeHeightJob r job118 (job118.block.steps[2]'(by decide +kernel))
  j119k0 : PrimeHeightJob r job119 (job119.block.steps[0]'(by decide +kernel))
  j119k1 : PrimeHeightJob r job119 (job119.block.steps[1]'(by decide +kernel))
  j120k0 : PrimeHeightJob r job120 (job120.block.steps[0]'(by decide +kernel))
  j121k1 : PrimeHeightJob r job121 (job121.block.steps[1]'(by decide +kernel))
  j122k0 : PrimeHeightJob r job122 (job122.block.steps[0]'(by decide +kernel))
  j123k0 : PrimeHeightJob r job123 (job123.block.steps[0]'(by decide +kernel))
  j125k0 : PrimeHeightJob r job125 (job125.block.steps[0]'(by decide +kernel))
end
end ClosedCusp.Sparse290.Condensed
namespace ClosedCusp.Sparse290.CondensedPoint16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
variable [grid : ClosedCusp.Sparse290.Condensed.WheelPrices]
include grid
def s111_0 := job111.block.steps[0]'(by decide +kernel)
theorem s111_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_0 :=
  pointPaid context.row job111 s111_0 ⟨(671/10400),(1/16),(566574226533413167/1000000000000000000),(17890),(2)⟩ ⟨(671/10400),(541/400),(22003151628203143/250000000000000000),(2739009191999173753/200000000000000000),(114033738196338103/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s111_1 := job111.block.steps[1]'(by decide +kernel)
theorem s111_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_1 :=
  pointPaid context.row job111 s111_1 ⟨(329/5200),(1/4),(412180317675032041/500000000000000000),(17872),(2)⟩ ⟨(329/5200),(77/50),(186328828433519227/1000000000000000000),(6854248152040939401/500000000000000000),(241460954822506467/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s111_2 := job111.block.steps[2]'(by decide +kernel)
theorem s111_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_2 :=
  pointPaid context.row job111 s111_2 ⟨(129/2080),(5/16),(233530744679027803/250000000000000000),(15756),(2)⟩ ⟨(129/2080),(641/400),(120151935415981013/500000000000000000),(13871502048644407637/1000000000000000000),(318611005245364351/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s111_3 := job111.block.steps[3]'(by decide +kernel)
theorem s111_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_3 :=
  pointPaid context.row job111 s111_3 ⟨(79/1300),(5/16),(233530744679027803/250000000000000000),(13049),(2)⟩ ⟨(79/1300),(641/400),(121076207036852913/500000000000000000),(14116269373053823157/1000000000000000000),(332402654745392223/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s111_4 := job111.block.steps[4]'(by decide +kernel)
theorem s111_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_4 :=
  pointPaid context.row job111 s111_4 ⟨(619/10400),(5/16),(233530744679027803/250000000000000000),(10807),(2)⟩ ⟨(619/10400),(641/400),(48878157107899167/200000000000000000),(14369829859480547629/1000000000000000000),(347538139684351653/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s111_5 := job111.block.steps[5]'(by decide +kernel)
theorem s111_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_5 :=
  pointPaid context.row job111 s111_5 ⟨(4747165000000000000000009231/80207573333333333333333472000),(5/16),(233530744679027803/250000000000000000),(10277),(2)⟩ ⟨(4747165000000000000000009231/80207573333333333333333472000),(641/400),(24506398691469579/100000000000000000),(14438971559873225173/1000000000000000000),(35183035356387459/100000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid111 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job111.block.steps, PrimeHeightJob r job111 s := by
  intro s hs
  change s∈[s111_0,s111_1,s111_2,s111_3,s111_4,s111_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s111_0_paid pe
  · exact s111_1_paid pe
  · exact s111_2_paid pe
  · exact s111_3_paid pe
  · exact s111_4_paid pe
  · exact s111_5_paid pe
#print axioms paid111
def s112_0 := job112.block.steps[0]'(by decide +kernel)
theorem s112_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_0 :=
  pointPaid context.row job112 s112_0 ⟨(303/5200),(5/16),(233530744679027803/250000000000000000),(8950),(2)⟩ ⟨(303/5200),(127/80),(123551502577941887/500000000000000000),(7326439089075723113/500000000000000000),(73063158524811153/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s112_1 := job112.block.steps[1]'(by decide +kernel)
theorem s112_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_1 :=
  pointPaid context.row job112 s112_1 ⟨(593/10400),(5/16),(233530744679027803/250000000000000000),(7413),(2)⟩ ⟨(593/10400),(127/80),(50077784783903571/200000000000000000),(2985253836629019549/200000000000000000),(76800232683810327/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s112_2 := job112.block.steps[2]'(by decide +kernel)
theorem s112_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_2 :=
  pointPaid context.row job112 s112_2 ⟨(29/520),(5/16),(233530744679027803/250000000000000000),(6139),(2)⟩ ⟨(29/520),(127/80),(254379107945754841/1000000000000000000),(15210055919323232807/1000000000000000000),(50621312062609939/125000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s112_3 := job112.block.steps[3]'(by decide +kernel)
theorem s112_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_3 :=
  pointPaid context.row job112 s112_3 ⟨(567/10400),(5/16),(233530744679027803/250000000000000000),(5084),(1)⟩ ⟨(567/10400),(127/80),(259173517545851013/1000000000000000000),(15504842827353692047/1000000000000000000),(214306788625411343/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s112_4 := job112.block.steps[4]'(by decide +kernel)
theorem s112_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_4 :=
  pointPaid context.row job112 s112_4 ⟨(1988042179487179487179491097/37018880000000000000000064000),(7/16),(599718823491774483/500000000000000000),(5094),(1)⟩ ⟨(1988042179487179487179491097/37018880000000000000000064000),(137/80),(85442669776314327/200000000000000000),(620484191855934511/40000000000000000),(353113698463450071/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job112.block.steps, PrimeHeightJob r job112 s := by
  intro s hs
  change s∈[s112_0,s112_1,s112_2,s112_3,s112_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s112_0_paid pe
  · exact s112_1_paid pe
  · exact s112_2_paid pe
  · exact s112_3_paid pe
  · exact s112_4_paid pe
#print axioms paid112
def s113_0 := job113.block.steps[0]'(by decide +kernel)
theorem s113_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_0 :=
  pointPaid context.row job113 s113_0 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),(4211),(1)⟩ ⟨(277/5200),(613/400),(106023931276879/400000000000000),(15898168593323808287/1000000000000000000),(460949480825977/1000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s113_1 := job113.block.steps[1]'(by decide +kernel)
theorem s113_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_1 :=
  pointPaid context.row job113 s113_1 ⟨(541/10400),(5/16),(233530744679027803/250000000000000000),(3487),(1)⟩ ⟨(541/10400),(613/400),(27223740489097771/100000000000000000),(1013782136231115823/62500000000000000),(49265708663324763/100000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s113_2 := job113.block.steps[2]'(by decide +kernel)
theorem s113_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_2 :=
  pointPaid context.row job113 s113_2 ⟨(16350218333333333333333365799/320830293333333333333333888000),(5/16),(233530744679027803/250000000000000000),(2973),(1)⟩ ⟨(16350218333333333333333365799/320830293333333333333333888000),(613/400),(279521470409538491/1000000000000000000),(3300695048911802251/200000000000000000),(65435621042956683/125000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid113 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job113.block.steps, PrimeHeightJob r job113 s := by
  intro s hs
  change s∈[s113_0,s113_1,s113_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s113_0_paid pe
  · exact s113_1_paid pe
  · exact s113_2_paid pe
#print axioms paid113
def s114_0 := job114.block.steps[0]'(by decide +kernel)
theorem s114_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_0 :=
  pointPaid context.row job114 s114_0 ⟨(33/650),(5/16),(233530744679027803/250000000000000000),(2888),(1)⟩ ⟨(33/650),(613/400),(280983858368364213/1000000000000000000),(16556201812525361829/1000000000000000000),(264781054177180213/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s114_1 := job114.block.steps[1]'(by decide +kernel)
theorem s114_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_1 :=
  pointPaid context.row job114 s114_1 ⟨(103/2080),(1/4),(412180317675032041/500000000000000000),(2247),(1)⟩ ⟨(103/2080),(147/100),(230307607916373377/1000000000000000000),(212738649125621691/12500000000000000),(91755253776157787/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s114_2 := job114.block.steps[2]'(by decide +kernel)
theorem s114_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_2 :=
  pointPaid context.row job114 s114_2 ⟨(251/5200),(1/4),(412180317675032041/500000000000000000),(1861),(1)⟩ ⟨(251/5200),(147/100),(9648783899113461/40000000000000000),(4347255917644744607/250000000000000000),(6268022380500287/12500000000000000)⟩ (by decide +kernel) rfl context.geometry
def s114_3 := job114.block.steps[3]'(by decide +kernel)
theorem s114_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_3 :=
  pointPaid context.row job114 s114_3 ⟨(39199504504504504504504583/812914594594594594594596000),(1/4),(412180317675032041/500000000000000000),(1847),(1)⟩ ⟨(39199504504504504504504583/812914594594594594594596000),(147/100),(120852617817147377/500000000000000000),(17403638532481370281/1000000000000000000),(251644415902816119/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid114 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job114.block.steps, PrimeHeightJob r job114 s := by
  intro s hs
  change s∈[s114_0,s114_1,s114_2,s114_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s114_0_paid pe
  · exact s114_1_paid pe
  · exact s114_2_paid pe
  · exact s114_3_paid pe
#print axioms paid114
def s115_0 := job115.block.steps[0]'(by decide +kernel)
theorem s115_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_0 :=
  pointPaid context.row job115 s115_0 ⟨(489/10400),(1/4),(412180317675032041/500000000000000000),(1541),(1)⟩ ⟨(489/10400),(147/100),(25465119540117469/100000000000000000),(2221924327222762157/125000000000000000),(22117305534663147/40000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s115_1 := job115.block.steps[1]'(by decide +kernel)
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_1 :=
  pointPaid context.row job115 s115_1 ⟨(119/2600),(1/4),(412180317675032041/500000000000000000),(1276),(1)⟩ ⟨(119/2600),(147/100),(271225797110601533/1000000000000000000),(18179325472991499863/1000000000000000000),(24629597598574387/40000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s115_2 := job115.block.steps[2]'(by decide +kernel)
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_2 :=
  pointPaid context.row job115 s115_2 ⟨(43773771666666666666666755147/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),(1222),(1)⟩ ⟨(43773771666666666666666755147/962490880000000000000001664000),(147/100),(27554721656716567/100000000000000000),(4568881699559566521/250000000000000000),(316063572096403043/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job115.block.steps, PrimeHeightJob r job115 s := by
  intro s hs
  change s∈[s115_0,s115_1,s115_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
#print axioms paid115
def s116_0 := job116.block.steps[0]'(by decide +kernel)
theorem s116_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_0 := grid.j116k0
def s116_1 := job116.block.steps[1]'(by decide +kernel)
theorem s116_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_1 := grid.j116k1
def s116_2 := job116.block.steps[2]'(by decide +kernel)
theorem s116_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_2 :=
  pointPaid context.row job116 s116_2 ⟨(2285296111111111111111115779/53471715555555555555555648000),(3/16),(727495707309100677/1000000000000000000),(759),(1)⟩ ⟨(2285296111111111111111115779/53471715555555555555555648000),(563/400),(66329269957235567/250000000000000000),(1938588030244953241/100000000000000000),(42791684966626509/62500000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job116.block.steps, PrimeHeightJob r job116 s := by
  intro s hs
  change s∈[s116_0,s116_1,s116_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
#print axioms paid116
def s117_0 := job117.block.steps[0]'(by decide +kernel)
theorem s117_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 := grid.j117k0
def s117_1 := job117.block.steps[1]'(by decide +kernel)
theorem s117_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 := grid.j117k1
def s117_2 := job117.block.steps[2]'(by decide +kernel)
theorem s117_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 := grid.j117k2
theorem paid117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job117.block.steps, PrimeHeightJob r job117 s := by
  intro s hs
  change s∈[s117_0,s117_1,s117_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
#print axioms paid117
def s118_0 := job118.block.steps[0]'(by decide +kernel)
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 :=
  pointPaid context.row job118 s118_0 ⟨(411/10400),(5/16),(233530744679027803/250000000000000000),(529),(1)⟩ ⟨(411/10400),(613/400),(21672913168582387/40000000000000000),(2034574468085106383/100000000000000000),(1535983436338514339/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s118_1 := job118.block.steps[1]'(by decide +kernel)
theorem s118_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := grid.j118k1
def s118_2 := job118.block.steps[2]'(by decide +kernel)
theorem s118_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := grid.j118k2
theorem paid118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job118.block.steps, PrimeHeightJob r job118 s := by
  intro s hs
  change s∈[s118_0,s118_1,s118_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
#print axioms paid118
end
end ClosedCusp.Sparse290.CondensedPoint16

namespace ClosedCusp.Sparse290.CondensedPoint24
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
variable [grid : ClosedCusp.Sparse290.Condensed.WheelPrices]
include grid
def s119_0 := job119.block.steps[0]'(by decide +kernel)
theorem s119_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := grid.j119k0
def s119_1 := job119.block.steps[1]'(by decide +kernel)
theorem s119_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := grid.j119k1
theorem paid119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job119.block.steps, PrimeHeightJob r job119 s := by
  intro s hs
  change s∈[s119_0,s119_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
#print axioms paid119
def s120_0 := job120.block.steps[0]'(by decide +kernel)
theorem s120_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := grid.j120k0
theorem paid120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job120.block.steps, PrimeHeightJob r job120 s := by
  intro s hs
  change s∈[s120_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s120_0_paid pe
#print axioms paid120
def s121_0 := job121.block.steps[0]'(by decide +kernel)
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 :=
  pointPaid context.row job121 s121_0 ⟨(93/2600),(7/8),(2877301338002865257/1000000000000000000),(527),(1)⟩ ⟨(93/2600),(419/200),(5153619617469146211/1000000000000000000),(1277194154059538181/62500000000000000),(7310708606046250173/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s121_1 := job121.block.steps[1]'(by decide +kernel)
theorem s121_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := grid.j121k1
theorem paid121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job121.block.steps, PrimeHeightJob r job121 s := by
  intro s hs
  change s∈[s121_0,s121_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
#print axioms paid121
def s122_0 := job122.block.steps[0]'(by decide +kernel)
theorem s122_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 := grid.j122k0
def s122_1 := job122.block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 :=
  pointPaid context.row job122 s122_1 ⟨(11073335000000000000000023549/320830293333333333333333888000),(17/16),(2093224372031816217/500000000000000000),(527),(1)⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(913/400),(10910212815797588839/1000000000000000000),(5116750135769197971/250000000000000000),(15483780933159295049/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job122.block.steps, PrimeHeightJob r job122 s := by
  intro s hs
  change s∈[s122_0,s122_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
#print axioms paid122
def s123_0 := job123.block.steps[0]'(by decide +kernel)
theorem s123_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := grid.j123k0
theorem paid123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job123.block.steps, PrimeHeightJob r job123 s := by
  intro s hs
  change s∈[s123_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s123_0_paid pe
#print axioms paid123
def s124_0 := job124.block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ124K0
  exact src
def s124_1 := job124.block.steps[1]'(by decide +kernel)
def caps124_1 : List (ℕ×ℕ) := [(36990,5254),(38655,5474),(40635,5728),(42405,5965),(44070,6179),(46110,6433),(48420,6739),(48540,6755),(48690,6781),(50520,7001),(52785,7289),(55245,7614),(55605,7654),(55920,7698),(57675,7909),(59985,8210),(62670,8539),(64230,8745)]
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_1 := by
  have sub : caps124_1 ⊆ Caps113u15.bounds := List.Sublist.subset ((by decide +kernel) : caps124_1.Sublist Caps113u15.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u15.sound c (sub hc))
    r context.adm context.deg 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job124 s124_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0,s124_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
#print axioms paid124
def s125_0 := job125.block.steps[0]'(by decide +kernel)
theorem s125_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_0 := grid.j125k0
theorem paid125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job125.block.steps, PrimeHeightJob r job125 s := by
  intro s hs
  change s∈[s125_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s125_0_paid pe
#print axioms paid125
def s126_0 := job126.block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ126K0
  exact src
def s126_1 := job126.block.steps[1]'(by decide +kernel)
theorem s126_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ126K1
  exact src
theorem paid126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job126.block.steps, PrimeHeightJob r job126 s := by
  intro s hs
  change s∈[s126_0,s126_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s126_0_paid pe
  · exact s126_1_paid pe
#print axioms paid126
end
end ClosedCusp.Sparse290.CondensedPoint24

namespace ClosedCusp.Sparse290.Condensed.BeforeWheels
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point0Bank : Ledger.Prices r plan := by
  refine ⟨[38, 39, 40, 41, 42, 43, 44, 45],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid38 pe
  rcases listed with rfl | listed
  · have e : job39=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid39 pe
  rcases listed with rfl | listed
  · have e : job40=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid40 pe
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid41 pe
  rcases listed with rfl | listed
  · have e : job42=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid42 pe
  rcases listed with rfl | listed
  · have e : job43=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid43 pe
  rcases listed with rfl | listed
  · have e : job44=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid44 pe
  subst j
  have e : job45=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Funded290.CondensedPoint0.paid45 pe
def Point8Bank : Ledger.Prices r plan := by
  refine ⟨[46, 47, 48, 49, 50, 51, 52, 110],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job46=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid46 pe
  rcases listed with rfl | listed
  · have e : job47=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid47 pe
  rcases listed with rfl | listed
  · have e : job48=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid48 pe
  rcases listed with rfl | listed
  · have e : job49=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid49 pe
  rcases listed with rfl | listed
  · have e : job50=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid50 pe
  rcases listed with rfl | listed
  · have e : job51=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid51 pe
  rcases listed with rfl | listed
  · have e : job52=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid52 pe
  subst j
  have e : job110=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Funded290.CondensedPoint8.paid110 pe
def Point16Bank [grid : ClosedCusp.Sparse290.Condensed.WheelPrices] : Ledger.Prices r plan := by
  refine ⟨[111, 112, 113, 114, 115, 116, 117, 118],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid111 pe
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid112 pe
  rcases listed with rfl | listed
  · have e : job113=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid113 pe
  rcases listed with rfl | listed
  · have e : job114=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid114 pe
  rcases listed with rfl | listed
  · have e : job115=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid115 pe
  rcases listed with rfl | listed
  · have e : job116=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid116 pe
  rcases listed with rfl | listed
  · have e : job117=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid117 pe
  subst j
  have e : job118=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Sparse290.CondensedPoint16.paid118 pe
def Point24Bank [grid : ClosedCusp.Sparse290.Condensed.WheelPrices] : Ledger.Prices r plan := by
  refine ⟨[119, 120, 121, 122, 123, 124, 125, 126],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job119=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid119 pe
  rcases listed with rfl | listed
  · have e : job120=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid120 pe
  rcases listed with rfl | listed
  · have e : job121=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid121 pe
  rcases listed with rfl | listed
  · have e : job122=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid122 pe
  rcases listed with rfl | listed
  · have e : job123=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid123 pe
  rcases listed with rfl | listed
  · have e : job124=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid124 pe
  rcases listed with rfl | listed
  · have e : job125=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid125 pe
  subst j
  have e : job126=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Sparse290.CondensedPoint24.paid126 pe
end
end ClosedCusp.Sparse290.Condensed.BeforeWheels

