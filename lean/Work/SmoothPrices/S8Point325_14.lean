import SmoothPrices.S8Plan325
import SmoothPrices.PointGroups
import SmoothPrices.S8Transfer325
import RowWheel
import CapsGroup113
import CapsGroup127
namespace K1Next.SmoothPrices.S8Row325.Point14
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s127_0 := (job 127).block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_0 := 
  pointPaid ctx.row (job 127) s127_0 ⟨(173/5200),(5/8),(1745171478730920719/1000000000000000000),516,1⟩ ⟨(173/5200),(369/200),(1922861261805457067/1000000000000000000),(4572940581345577649/200000000000000000),(303927875144320599/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s127_1 := (job 127).block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_1 := 
  pointPaid ctx.row (job 127) s127_1 ⟨(63801568333333333333333470169/1924981760000000000000003328000),(5/8),(1745171478730920719/1000000000000000000),505,1⟩ ⟨(63801568333333333333333470169/1924981760000000000000003328000),(369/200),(1951154217841260069/1000000000000000000),(11465184145994307767/500000000000000000),(6203112516432958759/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 127).block.steps,PrimeHeightJob r (job 127) s := by
  intro s hs
  change s ∈ [s127_0,s127_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
def s128_0 := (job 128).block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 128) s128_0 := 
  pointPaid ctx.row (job 128) s128_0 ⟨(41654898333333333333333423071/1283321173333333333333335552000),(3/4),(2240844535169032447/1000000000000000000),510,1⟩ ⟨(41654898333333333333333423071/1283321173333333333333335552000),(197/100),(399427691354260891/125000000000000000),(4583573977779182781/200000000000000000),(10133882808198923979/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 128).block.steps,PrimeHeightJob r (job 128) s := by
  intro s hs
  change s ∈ [s128_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s128_0_paid pe
def s129_0 := (job 129).block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_0 := 
  pointPaid ctx.row (job 129) s129_0 ⟨(333/10400),(13/16),(1269604759295020297/500000000000000000),504,1⟩ ⟨(333/10400),(813/400),(2068093391578455997/500000000000000000),(11481271615310967389/500000000000000000),(131589012169027653/10000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s129_1 := (job 129).block.steps[1]'(by decide +kernel)
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_1 := 
  pointPaid ctx.row (job 129) s129_1 ⟨(15290781666666666666666699761/481245440000000000000000832000),(7/8),(2877301338002865257/1000000000000000000),515,1⟩ ⟨(15290781666666666666666699761/481245440000000000000000832000),(419/200),(1308428937286285517/250000000000000000),(22905385103114592213/1000000000000000000),(3311454743365594569/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 129).block.steps,PrimeHeightJob r (job 129) s := by
  intro s hs
  change s ∈ [s129_0,s129_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s129_0_paid pe
  · exact s129_1_paid pe
def s130_0 := (job 130).block.steps[0]'(by decide +kernel)
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 130) s130_0 := 
  pointPaid ctx.row (job 130) s130_0 ⟨(119687811666666666666666926963/3849963520000000000000006656000),1,(738905609893065027/200000000000000000),520,1⟩ ⟨(119687811666666666666666926963/3849963520000000000000006656000),(111/50),(133954238936986793/15625000000000000),(22892913912402183923/1000000000000000000),(27054992762709484531/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 130).block.steps,PrimeHeightJob r (job 130) s := by
  intro s hs
  change s ∈ [s130_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s130_0_paid pe
def s131_0 := (job 131).block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_0 := 
  pointPaid ctx.row (job 131) s131_0 ⟨(2/65),(17/16),(2093224372031816217/500000000000000000),524,1⟩ ⟨(2/65),(913/400),(5475887533391369137/500000000000000000),(4574839421267760981/200000000000000000),(17241065850588324337/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s131_1 := (job 131).block.steps[1]'(by decide +kernel)
def capss131_1 : List (ℕ×ℕ) := [(37860,5369),(38430,5442),(39120,5539),(39930,5635),(40650,5731),(40845,5761),(41430,5832),(41790,5891),(42150,5934),(42255,5946),(42750,6012),(43050,6049),(43365,6089),(43935,6154),(44010,6169),(44430,6221),(44805,6281),(45285,6334),(45465,6361),(45690,6383),(45990,6420),(46200,6443),(46725,6519),(46860,6534),(47085,6559),(47340,6600),(47460,6614),(47880,6670),(48045,6686),(48090,6695),(48555,6758),(48780,6788),(48960,6821),(49080,6833),(49410,6865),(49620,6890),(49950,6940),(50040,6953),(50460,6998),(50550,7008),(50595,7017),(51345,7101),(51615,7139),(52095,7200),(52200,7212),(52395,7241),(52740,7281),(52800,7291),(53130,7331),(53430,7379),(53790,7435),(54000,7458),(54030,7462),(54270,7494),(54465,7516),(54690,7549),(54915,7570),(55110,7593),(55155,7604),(55395,7626),(55440,7633),(55500,7644),(55710,7672),(55980,7707),(56310,7744),(56445,7759),(56670,7782),(56910,7816),(56970,7822),(57435,7879),(57495,7891),(57690,7912),(57975,7948),(58005,7953),(58245,7980),(58545,8029),(58740,8044),(59100,8096),(59550,8148),(59775,8181),(60090,8216),(60150,8227),(60540,8272),(60735,8295),(60780,8302),(61155,8355),(62325,8484),(62640,8532),(62835,8549),(63000,8576),(63645,8666),(64560,8778),(64890,8834),(65355,8879),(66465,9022),(66630,9049),(66855,9071),(68100,9227),(68550,9285),(69285,9376),(70005,9468),(70635,9542),(70830,9570),(72180,9730),(73080,9850),(74220,9996),(74580,10041),(75900,10196),(76890,10318),(78840,10544),(79890,10694),(82005,10957),(83370,11123)]
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_1 := by
  have sub : capss131_1 ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : capss131_1.Sublist Caps127u15.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (job 131) s131_1 rfl (by decide +kernel) (by decide +kernel)
theorem p131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 131).block.steps,PrimeHeightJob r (job 131) s := by
  intro s hs
  change s ∈ [s131_0,s131_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
def s132_0 := (job 132).block.steps[0]'(by decide +kernel)
def capss132_0 : List (ℕ×ℕ) := [(36780,5224),(38850,5496),(41250,5814),(44070,6179),(45360,6343),(46320,6463),(47700,6647),(50400,6993),(53505,7391),(57135,7846),(57540,7894)]
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_0 := by
  have sub : capss132_0 ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : capss132_0.Sublist Caps113u15.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p113.wheel) (fun c hc=>Caps113u15.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl (.slab .leaf .leaf) (job 132) s132_0 rfl (by decide +kernel) (by decide +kernel)
def s132_1 := (job 132).block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job132.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (132,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job132 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job132) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 132).block.steps,PrimeHeightJob r (job 132) s := by
  intro s hs
  change s ∈ [s132_0,s132_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s132_0_paid pe
  · exact s132_1_paid pe
def s133_0 := (job 133).block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 133) s133_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job133.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (133,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job133 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job133) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 133).block.steps,PrimeHeightJob r (job 133) s := by
  intro s hs
  change s ∈ [s133_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s133_0_paid pe
def s134_0 := (job 134).block.steps[0]'(by decide +kernel)
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job134.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (134,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job134 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job134) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s134_1 := (job 134).block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job134.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (134,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job134 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job134) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 134).block.steps,PrimeHeightJob r (job 134) s := by
  intro s hs
  change s ∈ [s134_0,s134_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
def s135_0 := (job 135).block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 135) s135_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job135.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (135,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job135 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job135) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s135_1 := (job 135).block.steps[1]'(by decide +kernel)
theorem s135_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 135) s135_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job135.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (135,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job135 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job135) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 135).block.steps,PrimeHeightJob r (job 135) s := by
  intro s hs
  change s ∈ [s135_0,s135_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s135_0_paid pe
  · exact s135_1_paid pe
def s136_0 := (job 136).block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 136) s136_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job136.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (136,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job136 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job136) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 136).block.steps,PrimeHeightJob r (job 136) s := by
  intro s hs
  change s ∈ [s136_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s136_0_paid pe
def s137_0 := (job 137).block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job137.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (137,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job137 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job137) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s137_1 := (job 137).block.steps[1]'(by decide +kernel)
theorem s137_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job137.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (137,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job137 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job137) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 137).block.steps,PrimeHeightJob r (job 137) s := by
  intro s hs
  change s ∈ [s137_0,s137_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s137_0_paid pe
  · exact s137_1_paid pe
def s138_0 := (job 138).block.steps[0]'(by decide +kernel)
theorem s138_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 138) s138_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job138.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (138,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job138 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job138) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p138 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 138).block.steps,PrimeHeightJob r (job 138) s := by
  intro s hs
  change s ∈ [s138_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s138_0_paid pe
def s139_0 := (job 139).block.steps[0]'(by decide +kernel)
theorem s139_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 139) s139_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job139.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (139,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job139 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job139) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s139_1 := (job 139).block.steps[1]'(by decide +kernel)
theorem s139_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 139) s139_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job139.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (139,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job139 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job139) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p139 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 139).block.steps,PrimeHeightJob r (job 139) s := by
  intro s hs
  change s ∈ [s139_0,s139_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s139_0_paid pe
  · exact s139_1_paid pe
def s140_0 := (job 140).block.steps[0]'(by decide +kernel)
theorem s140_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 140) s140_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job140.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (140,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job140 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job140) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p140 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 140).block.steps,PrimeHeightJob r (job 140) s := by
  intro s hs
  change s ∈ [s140_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s140_0_paid pe
def slots : List ℕ := [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p127 pe
  · exact p128 pe
  · exact p129 pe
  · exact p130 pe
  · exact p131 pe
  · exact p132 pe
  · exact p133 pe
  · exact p134 pe
  · exact p135 pe
  · exact p136 pe
  · exact p137 pe
  · exact p138 pe
  · exact p139 pe
  · exact p140 pe
#print axioms paid
end
end K1Next.SmoothPrices.S8Row325.Point14
