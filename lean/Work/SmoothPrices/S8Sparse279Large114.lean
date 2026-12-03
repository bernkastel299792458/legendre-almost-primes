import SmoothPrices.S8PlanSparse279
namespace K1Next.SmoothPrices.S8Row279.Large114
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelTables
def J114K1caps : List (ℕ×ℕ) := [(360720,42396),(372586,43707),(385680,45144),(399774,46732),(415232,48439),(432350,50312),(451214,52386),(456496,52987),(468135,54263),(471786,54671),(480620,55647),(488943,56578),(494014,57131),(508416,58723),(524090,60434),(541022,62298),(559384,64311),(579222,66493),(600760,68852),(624013,71405)]
abbrev jobJ114K1 := Ledger.editJob values 114 Funded279.job114
theorem J114K1 : PrimeHeightJob r jobJ114K1 (jobJ114K1.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K1caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K1
def J114K2caps : List (ℕ×ℕ) := [(329250,38888),(339756,40066),(351446,41345),(364216,42767),(378092,44321),(393442,46010),(410192,47878),(415970,48516),(426372,49659),(428598,49915),(437592,50901),(445762,51799),(449754,52240),(462848,53692),(477096,55254),(492422,56956),(508986,58786),(527156,60764),(546740,62933),(567887,65266)]
abbrev jobJ114K2 := Ledger.editJob values 114 Funded279.job114
theorem J114K2 : PrimeHeightJob r jobJ114K2 (jobJ114K2.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K2caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K2
def J114K3caps : List (ℕ×ℕ) := [(300400,35676),(309726,36720),(320028,37860),(331442,39120),(343852,40514),(357482,42032),(372480,43698),(379082,44431),(388464,45460),(389018,45532),(398448,46585),(406394,47453),(409339,47782),(421100,49088),(433920,50499),(447822,52036),(462936,53703),(479350,55516),(497316,57484),(516808,59629)]
abbrev jobJ114K3 := Ledger.editJob values 114 Funded279.job114
theorem J114K3 : PrimeHeightJob r jobJ114K3 (jobJ114K3.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K3caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K3
def J114K4caps : List (ℕ×ℕ) := [(274206,32743),(282564,33682),(291760,34709),(301822,35839),(312998,37075),(325303,38448),(338882,39959),(345606,40705),(353952,41627),(354134,41648),(363416,42676),(370502,43477),(373344,43794),(384266,44991),(395976,46307),(408820,47718),(422786,49266),(438042,50949),(454764,52787),(470324,54505)]
abbrev jobJ114K4 := Ledger.editJob values 114 Funded279.job114
theorem J114K4 : PrimeHeightJob r jobJ114K4 (jobJ114K4.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K4caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K4
def J114K5caps : List (ℕ×ℕ) := [(250152,30071),(257756,30898),(265957,31837),(275108,32850),(285226,33981),(296454,35231),(308836,36617),(315156,37316),(322566,38147),(322956,38189),(331540,39134),(337781,39837),(340780,40175),(351042,41294),(362110,42538),(374156,43879),(387384,45339),(401742,46942),(417462,48681),(428021,49847)]
abbrev jobJ114K5 := Ledger.editJob values 114 Funded279.job114
theorem J114K5 : PrimeHeightJob r jobJ114K5 (jobJ114K5.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K5caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K5
def J114K6caps : List (ℕ×ℕ) := [(228444,27624),(235200,28381),(242611,29220),(250836,30141),(259950,31162),(270146,32295),(281496,33561),(287240,34218),(294074,34972),(294426,35008),(302198,35884),(307949,36527),(310686,36831),(320090,37866),(330456,39011),(341760,40276),(354176,41653),(367810,43167),(382720,44828),(389523,45583)]
abbrev jobJ114K6 := Ledger.editJob values 114 Funded279.job114
theorem J114K6 : PrimeHeightJob r jobJ114K6 (jobJ114K6.block.steps[6]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K6caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K6
def J114K7caps : List (ℕ×ℕ) := [(208674,25370),(214804,26069),(221487,26835),(228978,27670),(237082,28605),(246302,29618),(256572,30770),(261906,31369),(267996,32053),(268440,32098),(275492,32899),(280752,33479),(283226,33764),(291765,34711),(301060,35758),(311376,36897),(322680,38161),(335162,39547),(349020,41077),(354487,41687)]
abbrev jobJ114K7 := Ledger.editJob values 114 Funded279.job114
theorem J114K7 : PrimeHeightJob r jobJ114K7 (jobJ114K7.block.steps[7]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K7caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K7
def J114K8caps : List (ℕ×ℕ) := [(190614,23311),(196152,23956),(202180,24653),(208980,25411),(216392,26266),(224720,27197),(233986,28244),(238706,28773),(244346,29409),(244566,29433),(250950,30155),(255957,30709),(258072,30942),(265868,31821),(274566,32782),(284112,33854),(294602,35031),(306266,36325),(319176,37763),(322603,38153)]
abbrev jobJ114K8 := Ledger.editJob values 114 Funded279.job114
theorem J114K8 : PrimeHeightJob r jobJ114K8 (jobJ114K8.block.steps[8]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J114K8caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J114K8
end
end K1Next.SmoothPrices.S8Row279.Large114
