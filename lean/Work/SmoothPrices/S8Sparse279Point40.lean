import S8.RealRows.Funded279
import RowWheel
import CapsGroup127
import SmoothPrices.S8Wheel279
import CapsGroup113
import SmoothPrices.S8PlanSparse279
import SmoothPrices.S8Sparse279Large115
import SmoothPrices.S8Sparse279Large116
import SmoothPrices.S8Sparse279Large117
namespace K1Next.SmoothPrices.S8Row279.Point40
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables Q4 Q7 G28
abbrev job115 := Ledger.editJob values 115 Funded279.job115
abbrev job116 := Ledger.editJob values 116 Funded279.job116
abbrev job117 := Ledger.editJob values 117 Funded279.job117
abbrev job118 := Ledger.editJob values 118 Funded279.job118
abbrev job119 := Ledger.editJob values 119 Funded279.job119
abbrev job120 := Ledger.editJob values 120 Funded279.job120
abbrev job121 := Ledger.editJob values 121 Funded279.job121
abbrev job122 := Ledger.editJob values 122 Funded279.job122
def s115_0 := job115.block.steps[0]'(by decide +kernel)
theorem s115_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_0 := K1Next.SmoothPrices.S8Row279.Large115.J115K0
def s115_1 := job115.block.steps[1]'(by decide +kernel)
theorem s115_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_1 := K1Next.SmoothPrices.S8Row279.Large115.J115K1
def s115_2 := job115.block.steps[2]'(by decide +kernel)
theorem s115_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_2 := K1Next.SmoothPrices.S8Row279.Large115.J115K2
def s115_3 := job115.block.steps[3]'(by decide +kernel)
theorem s115_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_3 := K1Next.SmoothPrices.S8Row279.Large115.J115K3
def s115_4 := job115.block.steps[4]'(by decide +kernel)
theorem s115_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_4 := K1Next.SmoothPrices.S8Row279.Large115.J115K4
def s115_5 := job115.block.steps[5]'(by decide +kernel)
theorem s115_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_5 := K1Next.SmoothPrices.S8Row279.Large115.J115K5
def s115_6 := job115.block.steps[6]'(by decide +kernel)
theorem s115_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_6 := K1Next.SmoothPrices.S8Row279.Large115.J115K6
def s115_7 := job115.block.steps[7]'(by decide +kernel)
theorem s115_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_7 := K1Next.SmoothPrices.S8Row279.Large115.J115K7
def s115_8 := job115.block.steps[8]'(by decide +kernel)
theorem s115_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_8 := K1Next.SmoothPrices.S8Row279.Large115.J115K8
def s115_9 := job115.block.steps[9]'(by decide +kernel)
theorem s115_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_9 := K1Next.SmoothPrices.S8Row279.Large115.J115K9
theorem paid115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job115.block.steps, PrimeHeightJob r job115 s := by
  intro s hs
  change s∈[s115_0,s115_1,s115_2,s115_3,s115_4,s115_5,s115_6,s115_7,s115_8,s115_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
  · exact s115_3_paid pe
  · exact s115_4_paid pe
  · exact s115_5_paid pe
  · exact s115_6_paid pe
  · exact s115_7_paid pe
  · exact s115_8_paid pe
  · exact s115_9_paid pe
#print axioms paid115
def s116_0 := job116.block.steps[0]'(by decide +kernel)
theorem s116_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_0 := K1Next.SmoothPrices.S8Row279.Large116.J116K0
def s116_1 := job116.block.steps[1]'(by decide +kernel)
theorem s116_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_1 := K1Next.SmoothPrices.S8Row279.Large116.J116K1
def s116_2 := job116.block.steps[2]'(by decide +kernel)
theorem s116_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_2 := K1Next.SmoothPrices.S8Row279.Large116.J116K2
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
theorem s117_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 := K1Next.SmoothPrices.S8Row279.Large117.J117K0
def s117_1 := job117.block.steps[1]'(by decide +kernel)
theorem s117_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 := K1Next.SmoothPrices.S8Row279.Large117.J117K1
def s117_2 := job117.block.steps[2]'(by decide +kernel)
def caps117_2 : List (ℕ×ℕ) := [(55245,7614),(56835,7805),(58545,8029),(60540,8272),(62850,8551),(65355,8879),(67380,9135),(68100,9227),(68700,9308),(70305,9500),(70350,9507),(72180,9730),(74220,9996),(76500,10273),(79020,10573),(81600,10891),(84495,11263),(87660,11655)]
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 := by
  have sub : caps117_2 ⊆ Caps127u15.bounds := List.Sublist.subset ((by decide +kernel) : caps117_2.Sublist Caps127u15.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab .leaf .leaf) job117 s117_2 rfl (by decide +kernel) (by decide +kernel)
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
def caps118_0 : List (ℕ×ℕ) := [(52920,7310),(53730,7423),(54630,7537),(55500,7644),(56685,7786),(58005,7953),(58500,8019),(59385,8127),(59430,8132),(59730,8171),(60225,8234),(61200,8362),(62325,8484),(63360,8634),(64560,8778),(65355,8879),(66000,8968),(66210,8991),(67035,9094),(68085,9225),(69180,9366),(70350,9507),(71565,9648),(72180,9730),(72960,9827),(73590,9904),(73770,9936),(74625,10052),(75450,10154),(76500,10273),(77655,10415),(79020,10573),(80550,10768),(81450,10877)]
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 := by
  have sub : caps118_0 ⊆ Caps127u15.bounds := List.Sublist.subset ((by decide +kernel) : caps118_0.Sublist Caps127u15.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job118 s118_0 rfl (by decide +kernel) (by decide +kernel)
def s118_1 := job118.block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := by
  have src := ClosedCusp.Direct279.W0.paidJ118K1
  exact src
def s118_2 := job118.block.steps[2]'(by decide +kernel)
def caps118_2 : List (ℕ×ℕ) := [(44670,6251),(45195,6324),(45855,6402),(46575,6492),(47280,6591),(48090,6695),(48900,6813),(49350,6856),(49830,6922),(50385,6991),(50910,7055),(50970,7067),(51720,7151),(52200,7212),(52560,7256),(52680,7274),(53400,7374),(54255,7491),(54345,7506),(54690,7549),(55140,7600),(55155,7604),(55500,7644),(56010,7713),(56280,7740),(56670,7782),(57420,7876),(57495,7891),(58245,7980),(58350,7995),(59010,8083),(59865,8193),(60150,8227),(60540,8272),(60780,8302),(60915,8321),(61380,8378),(61920,8447),(62550,8519),(63135,8606),(63795,8688),(64470,8768),(64560,8778),(65355,8879),(66210,8991),(67035,9094),(68100,9227),(69180,9366),(70350,9507),(71430,9630)]
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := by
  have sub : caps118_2 ⊆ Caps127u15.bounds := List.Sublist.subset ((by decide +kernel) : caps118_2.Sublist Caps127u15.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job118 s118_2 rfl (by decide +kernel) (by decide +kernel)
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
def caps119_0 : List (ℕ×ℕ) := [(44220,6198),(44805,6281),(45690,6383),(46500,6483),(47340,6600),(48210,6712),(48780,6788),(48885,6810),(49620,6890),(50550,7008),(51345,7101),(51405,7111),(52290,7219),(53205,7348),(53790,7435),(54105,7472),(54525,7523),(55395,7626),(56310,7744),(56670,7782),(56835,7805),(57495,7891),(58425,8006),(59430,8132),(59535,8145),(59775,8181),(60225,8234),(61110,8345),(62070,8466),(62550,8519),(62850,8551),(63330,8627),(64125,8734),(64890,8834),(65745,8933),(66150,8978)]
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := by
  have sub : caps119_0 ⊆ Caps127u15.bounds := List.Sublist.subset ((by decide +kernel) : caps119_0.Sublist Caps127u15.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job119 s119_0 rfl (by decide +kernel) (by decide +kernel)
def s119_1 := job119.block.steps[1]'(by decide +kernel)
def caps119_1 : List (ℕ×ℕ) := [(39930,5635),(40290,5681),(40650,5731),(41025,5786),(41475,5844),(41970,5908),(42540,5984),(43050,6049),(43770,6139),(44010,6169),(44400,6216),(44430,6221),(44730,6261),(44805,6281),(45195,6324),(45285,6334),(45690,6383),(46200,6443),(46800,6525),(47280,6591),(47445,6612),(48090,6695),(48675,6778),(48780,6788),(48885,6810),(49080,6833),(49410,6865),(49620,6890),(49740,6910),(50040,6953),(50460,6998),(50550,7008),(50910,7055),(51510,7124),(51615,7139),(52140,7206),(52800,7291),(53205,7348),(53475,7388),(53700,7417),(53865,7438),(54030,7462),(54210,7482),(54240,7487),(54465,7516),(54690,7549),(54915,7570),(55050,7584),(55155,7604),(55500,7644),(55890,7693),(55935,7702),(56310,7744),(56835,7805),(56970,7822),(57420,7876),(58005,7953),(58170,7963),(58545,8029),(58845,8060),(59310,8114),(60090,8216),(60915,8321),(61785,8428),(62910,8564),(64020,8716),(65055,8853)]
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := by
  have sub : caps119_1 ⊆ Caps127u15.bounds := List.Sublist.subset ((by decide +kernel) : caps119_1.Sublist Caps127u15.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job119 s119_1 rfl (by decide +kernel) (by decide +kernel)
def s119_2 := job119.block.steps[2]'(by decide +kernel)
def caps119_2 : List (ℕ×ℕ) := [(36780,5224),(37290,5287),(37830,5366),(38430,5442),(38940,5513),(39090,5533),(39510,5574),(39915,5633),(40200,5666),(40560,5713),(40815,5754),(40845,5761),(40980,5777),(41475,5844),(41535,5853),(41685,5877),(41760,5885),(42000,5914),(42255,5946),(42405,5965),(42600,5992),(42855,6023),(43110,6056),(43245,6079),(43335,6085),(43830,6149),(43950,6157),(44025,6173),(44415,6218),(44610,6244),(44910,6285),(45045,6305),(45075,6310),(45480,6363),(45765,6394),(45930,6410),(46080,6429),(46110,6433),(46650,6502),(46770,6521),(47235,6580),(47280,6591),(47520,6626),(47670,6645),(48000,6677),(48135,6705),(48510,6747),(48570,6761),(48765,6786),(49050,6827),(49080,6833),(49410,6865),(49635,6894),(49665,6902),(49785,6917),(50130,6970),(50340,6988),(50595,7017),(50940,7061),(51180,7083),(51615,7139),(51825,7166),(52020,7194),(52110,7201),(52500,7250),(52545,7254),(52950,7317),(53070,7327),(53280,7353),(53430,7379),(53580,7397),(53910,7447),(54015,7460),(54450,7512),(54870,7560),(55080,7588),(55695,7670),(55740,7679),(56370,7753),(56460,7761),(57210,7861),(58200,7970),(59085,8093),(59235,8112)]
theorem s119_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 := by
  have sub : caps119_2 ⊆ Caps113u15.bounds := List.Sublist.subset ((by decide +kernel) : caps119_2.Sublist Caps113u15.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u15.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job119 s119_2 rfl (by decide +kernel) (by decide +kernel)
def s119_3 := job119.block.steps[3]'(by decide +kernel)
def caps119_3 : List (ℕ×ℕ) := [(36970,5195),(37810,5303),(38780,5424),(39810,5563),(40050,5594),(40710,5678),(41540,5783),(42420,5899),(43350,6018),(44210,6128),(44800,6205),(45540,6303),(46380,6406),(47320,6526),(48370,6653),(48910,6727),(49310,6777),(50030,6872),(50680,6958),(51520,7056),(52500,7175),(53500,7311),(53900,7360)]
theorem s119_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_3 := by
  have sub : caps119_3 ⊆ Caps113u10.bounds := List.Sublist.subset ((by decide +kernel) : caps119_3.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job119 s119_3 rfl (by decide +kernel) (by decide +kernel)
theorem paid119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job119.block.steps, PrimeHeightJob r job119 s := by
  intro s hs
  change s∈[s119_0,s119_1,s119_2,s119_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
  · exact s119_3_paid pe
#print axioms paid119
def s120_0 := job120.block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := by
  have src := ClosedCusp.Direct279.W0.paidJ120K0
  exact src
def s120_1 := job120.block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 := by
  have src := ClosedCusp.Direct279.W0.paidJ120K1
  exact src
def s120_2 := job120.block.steps[2]'(by decide +kernel)
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 := by
  have src := ClosedCusp.Direct279.W0.paidJ120K2
  exact src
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
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 := by
  have src := ClosedCusp.Direct279.W0.paidJ121K0
  exact src
def s121_1 := job121.block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := by
  have src := ClosedCusp.Direct279.W0.paidJ121K1
  exact src
def s121_2 := job121.block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 := by
  have src := ClosedCusp.Direct279.W0.paidJ121K2
  exact src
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
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 := by
  have src := ClosedCusp.Direct279.W0.paidJ122K0
  exact src
def s122_1 := job122.block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 := by
  have src := ClosedCusp.Direct279.W0.paidJ122K1
  exact src
def s122_2 := job122.block.steps[2]'(by decide +kernel)
theorem s122_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_2 := by
  have src := ClosedCusp.Direct279.W0.paidJ122K2
  exact src
theorem paid122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job122.block.steps, PrimeHeightJob r job122 s := by
  intro s hs
  change s∈[s122_0,s122_1,s122_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
  · exact s122_2_paid pe
#print axioms paid122
end
end K1Next.SmoothPrices.S8Row279.Point40
namespace K1Next.SmoothPrices.S8Row279
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[115, 116, 117, 118, 119, 120, 121, 122],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : Point40.job115=b := Option.some.inj atJob
    exact e ▸ Point40.paid115 pe
  rcases listed with rfl | listed
  · have e : Point40.job116=b := Option.some.inj atJob
    exact e ▸ Point40.paid116 pe
  rcases listed with rfl | listed
  · have e : Point40.job117=b := Option.some.inj atJob
    exact e ▸ Point40.paid117 pe
  rcases listed with rfl | listed
  · have e : Point40.job118=b := Option.some.inj atJob
    exact e ▸ Point40.paid118 pe
  rcases listed with rfl | listed
  · have e : Point40.job119=b := Option.some.inj atJob
    exact e ▸ Point40.paid119 pe
  rcases listed with rfl | listed
  · have e : Point40.job120=b := Option.some.inj atJob
    exact e ▸ Point40.paid120 pe
  rcases listed with rfl | listed
  · have e : Point40.job121=b := Option.some.inj atJob
    exact e ▸ Point40.paid121 pe
  subst j
  have e : Point40.job122=b := Option.some.inj atJob
  exact e ▸ Point40.paid122 pe
end
end K1Next.SmoothPrices.S8Row279
