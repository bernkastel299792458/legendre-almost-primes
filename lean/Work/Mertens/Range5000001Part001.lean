import Mertens.Range5000001Input
namespace DusartWork.Range5000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge96 : Span 2237 mask 4153909 4155797 3361280034323699 3361316074709428 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2723894703159/1000000000000) (2723924520403/1000000000000) (15240014784967/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge97 : Span 2237 mask 4155797 4157717 3361316074709428 3361349390617325 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2723924520398/1000000000000) (2723954828218/1000000000000) (15240476683518/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge98 : Span 2237 mask 4157717 4159601 3361349390617325 3361383503576958 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2723954828213/1000000000000) (2723984553267/1000000000000) (15240929714178/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge99 : Span 2237 mask 4159601 4161439 3361383503576958 3361417059859088 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2723984553262/1000000000000) (2724013538724/1000000000000) (15241371485887/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge100 : Span 2237 mask 4161439 4163039 3361417059859088 3361449791040103 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724013538719/1000000000000) (2724038759791/1000000000000) (15241755894380/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge101 : Span 2237 mask 4163039 4164613 3361449791040103 3361478183089055 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724038759786/1000000000000) (2724063560938/1000000000000) (15242133912102/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge102 : Span 2237 mask 4164613 4166119 3361478183089055 3361506023863931 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724063560933/1000000000000) (2724087281277/1000000000000) (15242495464968/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge103 : Span 2237 mask 4166119 4167661 3361506023863931 3361532773987890 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724087281272/1000000000000) (2724111559170/1000000000000) (15242865525137/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge104 : Span 2237 mask 4167661 4169387 3361532773987890 3361560053940298 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724111559165/1000000000000) (2724138722685/1000000000000) (15243279580573/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge105 : Span 2237 mask 4169387 4171117 3361560053940298 3361590562481077 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724138722680/1000000000000) (2724165937130/1000000000000) (15243694423615/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge106 : Span 2237 mask 4171117 4172873 3361590562481077 3361621327830567 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724165937125/1000000000000) (2724193548281/1000000000000) (15244115325372/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge107 : Span 2237 mask 4172873 4174631 3361621327830567 3361652349767897 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724193548276/1000000000000) (2724221178480/1000000000000) (15244536529130/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge108 : Span 2237 mask 4174631 4176391 3361652349767897 3361683358612981 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724221178475/1000000000000) (2724248827696/1000000000000) (15244958034432/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge109 : Span 2237 mask 4176391 4178333 3361683358612981 3361714623213123 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724248827691/1000000000000) (2724279321687/1000000000000) (15245422921132/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge110 : Span 2237 mask 4178333 4180153 3361714623213123 3361748837920873 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724279321682/1000000000000) (2724307886283/1000000000000) (15245858406704/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge111 : Span 2237 mask 4180153 4181987 3361748837920873 3361781151983919 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724307886278/1000000000000) (2724336657204/1000000000000) (15246297050408/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge112 : Span 2237 mask 4181987 4183759 3361781151983919 3361813452849117 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724336657199/1000000000000) (2724364442731/1000000000000) (15246720682688/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge113 : Span 2237 mask 4183759 4185449 3361813452849117 3361844663784004 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724364442726/1000000000000) (2724390930791/1000000000000) (15247124544086/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge114 : Span 2237 mask 4185449 4187093 3361844663784004 3361874517769119 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724390930786/1000000000000) (2724416686941/1000000000000) (15247517256364/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge115 : Span 2237 mask 4187093 4188671 3361874517769119 3361903553349574 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724416686936/1000000000000) (2724441398950/1000000000000) (15247894057817/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge116 : Span 2237 mask 4188671 4190119 3361903553349574 3361931234525154 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724441398945/1000000000000) (2724464066390/1000000000000) (15248239692452/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge117 : Span 2237 mask 4190119 4191581 3361931234525154 3361956756992409 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724464066385/1000000000000) (2724486944523/1000000000000) (15248588547700/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge118 : Span 2237 mask 4191581 4193051 3361956756992409 3361982539256270 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724486944518/1000000000000) (2724509939273/1000000000000) (15248939189210/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge119 : Span 2237 mask 4193051 4194583 3361982539256270 3362008580556813 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724509939268/1000000000000) (2724533894730/1000000000000) (15249304488893/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge120 : Span 2237 mask 4194583 4196089 3362008580556813 3362035417650561 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724533894725/1000000000000) (2724557434547/1000000000000) (15249663458953/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge121 : Span 2237 mask 4196089 4197629 3362035417650561 3362061976686641 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724557434542/1000000000000) (2724581496499/1000000000000) (15250030400043/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge122 : Span 2237 mask 4197629 4199281 3362061976686641 3362089061877541 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724581496494/1000000000000) (2724607297956/1000000000000) (15250423878125/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge123 : Span 2237 mask 4199281 4200821 3362089061877541 3362118013077166 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724607297951/1000000000000) (2724631340423/1000000000000) (15250790540344/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge124 : Span 2237 mask 4200821 4202327 3362118013077166 3362145078030498 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724631340418/1000000000000) (2724654843001/1000000000000) (15251148977447/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge125 : Span 2237 mask 4202327 4203911 3362145078030498 3362171597515055 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724654842996/1000000000000) (2724679553162/1000000000000) (15251525840443/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge126 : Span 2237 mask 4203911 4205437 3362171597515055 3362199445976621 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724679553157/1000000000000) (2724703349150/1000000000000) (15251888769892/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge127 : Span 2237 mask 4205437 4206773 3362199445976621 3362226214149858 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724703349145/1000000000000) (2724724174782/1000000000000) (15252206403430/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge128 : Span 2237 mask 4206773 4208209 3362226214149858 3362249762514172 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724724174777/1000000000000) (2724746551363/1000000000000) (15252547699469/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge129 : Span 2237 mask 4208209 4209683 3362249762514172 3362274907805075 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724746551358/1000000000000) (2724769511620/1000000000000) (15252897905914/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge130 : Span 2237 mask 4209683 4211107 3362274907805075 3362300846674331 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724769511615/1000000000000) (2724791684902/1000000000000) (15253236116465/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge131 : Span 2237 mask 4211107 4212449 3362300846674331 3362325707547600 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724791684897/1000000000000) (2724812574040/1000000000000) (15253554746747/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge132 : Span 2237 mask 4212449 4213907 3362325707547600 3362349224158528 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724812574035/1000000000000) (2724835260761/1000000000000) (15253900803812/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge133 : Span 2237 mask 4213907 4215413 3362349224158528 3362374869508936 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724835260756/1000000000000) (2724858685590/1000000000000) (15254258128013/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge134 : Span 2237 mask 4215413 4216957 3362374869508936 3362401039747786 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724858685585/1000000000000) (2724882692227/1000000000000) (15254624335857/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge135 : Span 2237 mask 4216957 4218469 3362401039747786 3362428268125300 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724882692222/1000000000000) (2724906192243/1000000000000) (15254982823980/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge136 : Span 2237 mask 4218469 4220137 3362428268125300 3362454685956505 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724906192238/1000000000000) (2724932106454/1000000000000) (15255378149943/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge137 : Span 2237 mask 4220137 4221583 3362454685956505 3362483761242284 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724932106449/1000000000000) (2724954562821/1000000000000) (15255720734159/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge138 : Span 2237 mask 4221583 4223027 3362483761242284 3362509093578643 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724954562816/1000000000000) (2724976979950/1000000000000) (15256062727457/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge139 : Span 2237 mask 4223027 4224461 3362509093578643 3362534150662286 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724976979945/1000000000000) (2724999233755/1000000000000) (15256402236673/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge140 : Span 2237 mask 4224461 4225841 3362534150662286 3362559199551218 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2724999233750/1000000000000) (2725020641951/1000000000000) (15256728852222/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge141 : Span 2237 mask 4225841 4227313 3362559199551218 3362583440751339 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725020641946/1000000000000) (2725043469151/1000000000000) (15257077124598/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge142 : Span 2237 mask 4227313 4228837 3362583440751339 3362609004782434 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725043469146/1000000000000) (2725067093825/1000000000000) (15257437572323/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge143 : Span 2237 mask 4228837 4230397 3362609004782434 3362635624447872 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725067093820/1000000000000) (2725091267167/1000000000000) (15257806400049/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge144 : Span 2237 mask 4230397 4231943 3362635624447872 3362663032050385 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725091267162/1000000000000) (2725115214201/1000000000000) (15258171783623/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge145 : Span 2237 mask 4231943 4233571 3362663032050385 3362689897392017 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725115214196/1000000000000) (2725140421313/1000000000000) (15258556402920/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge146 : Span 2237 mask 4233571 4235129 3362689897392017 3362718348851294 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725140421308/1000000000000) (2725164534911/1000000000000) (15258924346056/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge147 : Span 2237 mask 4235129 4236937 3362718348851294 3362745459938101 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725164534906/1000000000000) (2725192505983/1000000000000) (15259351160490/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge148 : Span 2237 mask 4236937 4238833 3362745459938101 3362776809845146 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725192505978/1000000000000) (2725221824820/1000000000000) (15259798553477/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge149 : Span 2237 mask 4238833 4240711 3362776809845146 3362810004297243 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725221824815/1000000000000) (2725250851542/1000000000000) (15260241501832/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge150 : Span 2237 mask 4240711 4242451 3362810004297243 3362842653981442 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725250851537/1000000000000) (2725277733088/1000000000000) (15260651726233/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge151 : Span 2237 mask 4242451 4244137 3362842653981442 3362872902254443 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725277733083/1000000000000) (2725303769175/1000000000000) (15261049059065/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge152 : Span 2237 mask 4244137 4245929 3362872902254443 3362902077511291 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725303769170/1000000000000) (2725331430090/1000000000000) (15261471199488/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge153 : Span 2237 mask 4245929 4247809 3362902077511291 3362933360668593 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725331430085/1000000000000) (2725360435987/1000000000000) (15261913878560/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge154 : Span 2237 mask 4247809 4249633 3362933360668593 3362965955021437 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725360435982/1000000000000) (2725388564807/1000000000000) (15262343184233/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge155 : Span 2237 mask 4249633 4251349 3362965955021437 3362997476842512 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725388564802/1000000000000) (2725415016363/1000000000000) (15262746902303/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge156 : Span 2237 mask 4251349 4252991 3362997476842512 3363027397264748 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725415016358/1000000000000) (2725440316586/1000000000000) (15263133058083/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge157 : Span 2237 mask 4252991 4254557 3363027397264748 3363055983288803 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725440316581/1000000000000) (2725464436093/1000000000000) (15263501201764/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge158 : Span 2237 mask 4254557 4256227 3363055983288803 3363082970804784 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725464436088/1000000000000) (2725490146985/1000000000000) (15263893645050/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge159 : Span 2237 mask 4256227 4257949 3363082970804784 3363112063592241 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725490146980/1000000000000) (2725516647203/1000000000000) (15264298146912/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge160 : Span 2237 mask 4257949 4259641 3363112063592241 3363141673237124 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725516647198/1000000000000) (2725542674624/1000000000000) (15264695442396/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge161 : Span 2237 mask 4259641 4261273 3363141673237124 3363171006965702 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725542674619/1000000000000) (2725567768652/1000000000000) (15265078499899/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge162 : Span 2237 mask 4261273 4262969 3363171006965702 3363199272514920 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725567768647/1000000000000) (2725593835912/1000000000000) (15265476423849/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge163 : Span 2237 mask 4262969 4264633 3363199272514920 3363228583288840 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725593835907/1000000000000) (2725619400599/1000000000000) (15265866685970/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge164 : Span 2237 mask 4264633 4266307 3363228583288840 3363257355045602 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725619400594/1000000000000) (2725645108198/1000000000000) (15266259139796/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge165 : Span 2237 mask 4266307 4268171 3363257355045602 3363286378486602 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725645108193/1000000000000) (2725673720981/1000000000000) (15266695956208/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge166 : Span 2237 mask 4268171 4270073 3363286378486602 3363318554018335 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725673720976/1000000000000) (2725702903352/1000000000000) (15267141481080/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge167 : Span 2237 mask 4270073 4271809 3363318554018335 3363351506288604 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725702903347/1000000000000) (2725729526698/1000000000000) (15267547948887/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge168 : Span 2237 mask 4271809 4273609 3363351506288604 3363381546209518 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725729526693/1000000000000) (2725757119380/1000000000000) (15267969227291/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge169 : Span 2237 mask 4273609 4275287 3363381546209518 3363412364325205 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725757119375/1000000000000) (2725782830741/1000000000000) (15268361792605/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge170 : Span 2237 mask 4275287 4277197 3363412364325205 3363441326395798 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725782830736/1000000000000) (2725812083868/1000000000000) (15268808446473/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge171 : Span 2237 mask 4277197 4279141 3363441326395798 3363474486209322 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725812083863/1000000000000) (2725841843443/1000000000000) (15269262846483/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge172 : Span 2237 mask 4279141 4281107 3363474486209322 3363507894395054 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725841843438/1000000000000) (2725871925156/1000000000000) (15269722178977/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge173 : Span 2237 mask 4281107 4282951 3363507894395054 3363541813305414 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725871925151/1000000000000) (2725900126776/1000000000000) (15270152815956/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge174 : Span 2237 mask 4282951 4285019 3363541813305414 3363573351013444 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725900126771/1000000000000) (2725931738804/1000000000000) (15270635544079/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge175 : Span 2237 mask 4285019 4287197 3363573351013444 3363609076682160 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725931738799/1000000000000) (2725965014752/1000000000000) (15271143697408/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge176 : Span 2237 mask 4287197 4289489 3363609076682160 3363646622034720 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2725965014747/1000000000000) (2726000012971/1000000000000) (15271678169593/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge177 : Span 2237 mask 4289489 4291813 3363646622034720 3363685983716242 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726000012966/1000000000000) (2726035479483/1000000000000) (15272219812355/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge178 : Span 2237 mask 4291813 4294099 3363685983716242 3363725849113535 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726035479478/1000000000000) (2726070346120/1000000000000) (15272752312584/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge179 : Span 2237 mask 4294099 4296473 3363725849113535 3363765168023831 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726070346115/1000000000000) (2726106534028/1000000000000) (15273305011533/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge180 : Span 2237 mask 4296473 4298821 3363765168023831 3363805775021729 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726106534023/1000000000000) (2726142304656/1000000000000) (15273851357024/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge181 : Span 2237 mask 4298821 4301039 3363805775021729 3363846098576400 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726142304651/1000000000000) (2726176075684/1000000000000) (15274367179386/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge182 : Span 2237 mask 4301039 4303199 3363846098576400 3363884045784540 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726176075679/1000000000000) (2726208945780/1000000000000) (15274869257558/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge183 : Span 2237 mask 4303199 4305361 3363884045784540 3363921190470082 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726208945775/1000000000000) (2726241828713/1000000000000) (15275371548312/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge184 : Span 2237 mask 4305361 4307519 3363921190470082 3363958053525533 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726241828708/1000000000000) (2726274633267/1000000000000) (15275872658288/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge185 : Span 2237 mask 4307519 4309709 3363958053525533 3363995159975464 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726274633262/1000000000000) (2726307906368/1000000000000) (15276380942402/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge186 : Span 2237 mask 4309709 4312019 3363995159975464 3364032508170853 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726307906363/1000000000000) (2726342983136/1000000000000) (15276916797872/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge187 : Span 2237 mask 4312019 4314119 3364032508170853 3364071926150138 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726342983131/1000000000000) (2726374853738/1000000000000) (15277403690162/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge188 : Span 2237 mask 4314119 4316443 3364071926150138 3364107931220541 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726374853733/1000000000000) (2726410104608/1000000000000) (15277942241430/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge189 : Span 2237 mask 4316443 4318553 3364107931220541 3364147569127464 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726410104603/1000000000000) (2726442091977/1000000000000) (15278430950410/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge190 : Span 2237 mask 4318553 4320643 3364147569127464 3364183538786376 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726442091972/1000000000000) (2726473759736/1000000000000) (15278914791739/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge191 : Span 2237 mask 4320643 4323071 3364183538786376 3364219229302900 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2726473759731/1000000000000) (2726510528396/1000000000000) (15279476587297/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 2237 mask 4153909 4323071 3361280034323699 3364219229302900 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge96 (Grid.join edge97 edge98)) (Grid.join edge99 (Grid.join edge100 edge101))) (Grid.join (Grid.join edge102 (Grid.join edge103 edge104)) (Grid.join edge105 (Grid.join edge106 edge107)))) (Grid.join (Grid.join (Grid.join edge108 (Grid.join edge109 edge110)) (Grid.join edge111 (Grid.join edge112 edge113))) (Grid.join (Grid.join edge114 (Grid.join edge115 edge116)) (Grid.join edge117 (Grid.join edge118 edge119))))) (Grid.join (Grid.join (Grid.join (Grid.join edge120 (Grid.join edge121 edge122)) (Grid.join edge123 (Grid.join edge124 edge125))) (Grid.join (Grid.join edge126 (Grid.join edge127 edge128)) (Grid.join edge129 (Grid.join edge130 edge131)))) (Grid.join (Grid.join (Grid.join edge132 (Grid.join edge133 edge134)) (Grid.join edge135 (Grid.join edge136 edge137))) (Grid.join (Grid.join edge138 (Grid.join edge139 edge140)) (Grid.join edge141 (Grid.join edge142 edge143)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge144 (Grid.join edge145 edge146)) (Grid.join edge147 (Grid.join edge148 edge149))) (Grid.join (Grid.join edge150 (Grid.join edge151 edge152)) (Grid.join edge153 (Grid.join edge154 edge155)))) (Grid.join (Grid.join (Grid.join edge156 (Grid.join edge157 edge158)) (Grid.join edge159 (Grid.join edge160 edge161))) (Grid.join (Grid.join edge162 (Grid.join edge163 edge164)) (Grid.join edge165 (Grid.join edge166 edge167))))) (Grid.join (Grid.join (Grid.join (Grid.join edge168 (Grid.join edge169 edge170)) (Grid.join edge171 (Grid.join edge172 edge173))) (Grid.join (Grid.join edge174 (Grid.join edge175 edge176)) (Grid.join edge177 (Grid.join edge178 edge179)))) (Grid.join (Grid.join (Grid.join edge180 (Grid.join edge181 edge182)) (Grid.join edge183 (Grid.join edge184 edge185))) (Grid.join (Grid.join edge186 (Grid.join edge187 edge188)) (Grid.join edge189 (Grid.join edge190 edge191)))))))
end DusartWork.Range5000001
