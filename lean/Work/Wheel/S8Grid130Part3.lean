import Wheel.S8Grid130Cap1
import Wheel.S8Grid130Cap2
import Wheel.S8Grid130Cap4
namespace ClosedCusp.S8Grid130
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box1952 : List (ℕ×ℕ) := [(6276,997),(6380,1011),(6484,1028),(6588,1045),(6724,1061),(6780,1070),(6864,1082),(6876,1084),(6948,1096),(7028,1108),(7036,1109),(7124,1123),(7200,1133),(7228,1137),(7300,1148),(7332,1154),(7360,1159),(7364,1160),(7412,1164),(7480,1170),(7492,1172),(7596,1185),(7604,1187),(7652,1194),(7700,1201),(7828,1218),(7840,1221),(7864,1225),(7920,1232),(7956,1238),(7972,1241),(8024,1249),(8040,1251),(8076,1257),(8124,1265),(8188,1273),(8208,1277),(8248,1283),(8324,1292),(8372,1298),(8404,1304),(8500,1317),(8544,1324),(8620,1332),(8704,1344),(8748,1351),(8872,1371),(8960,1383),(8988,1390),(9128,1408),(9204,1417),(9288,1430),(9444,1453),(9464,1455),(9700,1483),(9952,1519),(10220,1559),(10244,1563)]
theorem paid1952 : PrimeHeightJob row job cell1952 := by
  have inc : box1952 ⊆ caps4 := List.Sublist.subset (by decide +kernel : box1952.Sublist caps4)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound4 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell1952 rfl (by decide +kernel) (by decide +kernel)
private def box1960 : List (ℕ×ℕ) := [(5256,848),(5340,861),(5400,874),(5488,884),(5608,899),(5676,908),(5748,918),(5760,921),(5840,934),(5896,941),(5952,947),(6052,966),(6104,973),(6164,981),(6172,982),(6232,991),(6300,1001),(6384,1012),(6440,1021),(6448,1022),(6480,1026),(6568,1041),(6576,1042),(6604,1046),(6612,1047),(6648,1053),(6668,1055),(6676,1056),(6692,1059),(6704,1061),(6748,1066),(6780,1070),(6792,1073),(6796,1074),(6864,1082),(6928,1092),(6936,1093),(6980,1100),(7004,1104),(7072,1113),(7080,1115),(7152,1127),(7192,1132),(7228,1137),(7236,1139),(7260,1142),(7320,1151),(7392,1161),(7428,1166),(7580,1183),(7608,1188),(7728,1207),(7856,1223),(7864,1225),(7908,1231),(8080,1259),(8272,1287),(8500,1317),(8516,1319)]
theorem paid1960 : PrimeHeightJob row job cell1960 := by
  have inc : box1960 ⊆ caps4 := List.Sublist.subset (by decide +kernel : box1960.Sublist caps4)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound4 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell1960 rfl (by decide +kernel) (by decide +kernel)
private def box1968 : List (ℕ×ℕ) := [(4410,714),(4478,726),(4566,737),(4646,752),(4734,763),(4740,765),(4780,772),(4838,780),(4900,789),(4960,797),(4974,799),(5050,811),(5096,816),(5102,817),(5130,823),(5136,824),(5180,829),(5234,837),(5238,838),(5258,840),(5288,846),(5344,854),(5420,864),(5438,866),(5468,872),(5490,873),(5502,876),(5544,879),(5602,888),(5612,888),(5616,889),(5642,892),(5682,898),(5738,908),(5754,910),(5806,920),(5810,921),(5868,927),(5882,930),(5970,942),(6010,947),(6018,948),(6056,956),(6060,956),(6180,970),(6188,973),(6308,989),(6384,999),(6466,1010),(6548,1026),(6608,1035),(6756,1058),(6916,1082),(7080,1103)]
theorem paid1968 : PrimeHeightJob row job cell1968 := by
  have inc : box1968 ⊆ caps2 := List.Sublist.subset (by decide +kernel : box1968.Sublist caps2)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound2 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell1968 rfl (by decide +kernel) (by decide +kernel)
private def box1976 : List (ℕ×ℕ) := [(3686,607),(3752,616),(3834,627),(3924,641),(3966,647),(4016,656),(4020,657),(4070,666),(4106,671),(4130,674),(4206,684),(4224,686),(4260,691),(4302,696),(4326,699),(4356,706),(4380,710),(4386,712),(4426,717),(4478,726),(4494,728),(4542,735),(4570,738),(4584,741),(4620,743),(4626,745),(4642,750),(4668,754),(4680,756),(4712,759),(4746,766),(4776,771),(4790,773),(4802,776),(4838,780),(4892,786),(4950,795),(4980,801),(4984,802),(5000,804),(5052,812),(5066,813),(5108,818),(5130,823),(5216,834),(5238,838),(5296,848),(5370,859),(5394,861),(5454,869),(5532,877),(5686,899),(5844,924),(5886,931)]
theorem paid1976 : PrimeHeightJob row job cell1976 := by
  have inc : box1976 ⊆ caps2 := List.Sublist.subset (by decide +kernel : box1976.Sublist caps2)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound2 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell1976 rfl (by decide +kernel) (by decide +kernel)
private def box1984 : List (ℕ×ℕ) := [(3102,515),(3156,526),(3210,535),(3276,544),(3312,549),(3346,555),(3376,562),(3416,567),(3458,574),(3512,579),(3520,581),(3542,585),(3572,589),(3578,591),(3618,594),(3620,595),(3656,601),(3660,602),(3704,609),(3744,614),(3752,616),(3796,623),(3804,624),(3830,626),(3856,629),(3872,631),(3882,633),(3894,635),(3912,637),(3960,645),(3962,646),(3966,647),(3998,653),(4036,659),(4066,665),(4070,666),(4104,670),(4106,671),(4156,676),(4202,683),(4208,685),(4214,686),(4296,694),(4326,699),(4366,708),(4436,720),(4504,731),(4542,735),(4606,742),(4712,759),(4806,777),(4894,787)]
theorem paid1984 : PrimeHeightJob row job cell1984 := by
  have inc : box1984 ⊆ caps2 := List.Sublist.subset (by decide +kernel : box1984.Sublist caps2)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound2 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell1984 rfl (by decide +kernel) (by decide +kernel)
private def box1992 : List (ℕ×ℕ) := [(2594,439),(2644,448),(2702,457),(2774,467),(2826,475),(2846,479),(2892,484),(2948,492),(2972,495),(2982,496),(3034,506),(3056,509),(3102,515),(3140,523),(3152,526),(3158,528),(3162,529),(3180,531),(3204,534),(3210,535),(3222,538),(3246,541),(3268,544),(3276,544),(3278,545),(3324,551),(3332,552),(3347,556),(3354,559),(3394,564),(3422,568),(3438,570),(3510,578),(3515,580),(3516,580),(3572,590),(3620,596),(3648,600),(3736,613),(3744,614),(3781,619),(3840,628),(3960,645),(4066,665),(4068,666)]
theorem paid1992 : PrimeHeightJob row job cell1992 := by
  have inc : box1992 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box1992.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell1992 rfl (by decide +kernel) (by decide +kernel)
private def box2000 : List (ℕ×ℕ) := [(2172,373),(2226,381),(2296,390),(2330,396),(2376,403),(2386,405),(2456,415),(2466,417),(2483,420),(2506,427),(2536,431),(2556,433),(2568,435),(2586,437),(2630,445),(2636,446),(2640,447),(2644,448),(2650,450),(2674,452),(2680,453),(2694,456),(2712,458),(2722,460),(2731,461),(2736,461),(2750,464),(2792,469),(2802,471),(2828,476),(2880,482),(2924,487),(2933,489),(2946,491),(2982,496),(3010,503),(3086,513),(3149,524),(3152,526),(3222,538),(3320,550),(3382,563)]
theorem paid2000 : PrimeHeightJob row job cell2000 := by
  have inc : box2000 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2000.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2000 rfl (by decide +kernel) (by decide +kernel)
private def box2008 : List (ℕ×ℕ) := [(1816,317),(1850,323),(1892,330),(1936,336),(1940,337),(1966,342),(1992,346),(1994,347),(2020,352),(2036,355),(2050,356),(2060,357),(2076,360),(2100,362),(2102,363),(2132,367),(2160,371),(2172,373),(2178,374),(2198,378),(2220,380),(2226,381),(2260,386),(2282,388),(2284,388),(2310,391),(2318,393),(2352,399),(2360,400),(2430,409),(2440,411),(2446,413),(2483,420),(2506,427),(2532,430),(2590,438),(2594,439),(2623,445),(2646,449),(2712,458),(2798,470),(2811,473)]
theorem paid2008 : PrimeHeightJob row job cell2008 := by
  have inc : box2008 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2008.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2008 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2008
end ClosedCusp.S8Grid130
