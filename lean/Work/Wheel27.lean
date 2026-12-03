import AllLayers
import Caps73u1
import Caps73u10
import Caps73u4
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow27Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c684bounds : List (ℕ × ℕ) := [(20540,3027),(20950,3076),(21370,3138),(21810,3201),(22320,3266),(22860,3342),(23530,3424),(24240,3523),(24970,3629),(25870,3739),(26870,3875),(27130,3912),(27390,3947),(27660,3986),(27900,4015),(27990,4025),(28350,4071),(28690,4123),(29080,4175),(29530,4232),(30050,4296),(30640,4373),(31290,4459),(32030,4552),(32820,4661),(33750,4776),(34810,4910),(35930,5066),(37150,5224)]
def c684tree : CapTree := (.slab .leaf .leaf)
theorem c684 : PaidIndex 27 684 := by
  have sub : c684bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c684bounds.Sublist Caps73u10.bounds)
  exact c684tree.paid (domain := p73.wheel) (blocks := c684bounds) (fun c h => Caps73u10.sound c (sub h)) 27 684 (by decide +kernel)
def c686bounds : List (ℕ × ℕ) := [(19050,2824),(19290,2858),(19590,2895),(19910,2940),(20260,2989),(20620,3040),(21040,3095),(21520,3158),(22040,3230),(22650,3308),(23310,3397),(24030,3499),(24870,3606),(25110,3642),(25230,3660),(25350,3679),(25500,3696),(25680,3718),(25780,3733),(25890,3743),(25920,3751),(26100,3776),(26370,3807),(26700,3846),(27000,3894),(27280,3937),(27620,3978),(28000,4028),(28420,4083),(28830,4143),(29320,4204),(29860,4275),(30480,4355),(31210,4445),(32030,4552),(32940,4671),(33990,4805),(34430,4865)]
def c686tree : CapTree := (.slab .leaf .leaf)
theorem c686 : PaidIndex 27 686 := by
  have sub : c686bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c686bounds.Sublist Caps73u10.bounds)
  exact c686tree.paid (domain := p73.wheel) (blocks := c686bounds) (fun c h => Caps73u10.sound c (sub h)) 27 686 (by decide +kernel)
def c687bounds : List (ℕ × ℕ) := [(18360,2730),(18600,2762),(18820,2797),(19120,2831),(19440,2875),(19800,2922),(20190,2978),(20610,3037),(21130,3100),(21660,3177),(22260,3257),(22900,3348),(23660,3444),(24210,3516),(24340,3538),(24490,3558),(24660,3578),(24860,3604),(24980,3631),(25030,3634),(25200,3657),(25380,3682),(25590,3709),(25870,3739),(26140,3781),(26470,3820),(26830,3869),(27200,3920),(27600,3974),(28020,4032),(28500,4095),(29010,4164),(29610,4240),(30270,4326),(31030,4424),(31850,4535),(32740,4654),(33150,4701)]
def c687tree : CapTree := (.slab .leaf .leaf)
theorem c687 : PaidIndex 27 687 := by
  have sub : c687bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c687bounds.Sublist Caps73u10.bounds)
  exact c687tree.paid (domain := p73.wheel) (blocks := c687bounds) (fun c h => Caps73u10.sound c (sub h)) 27 687 (by decide +kernel)
def c688bounds : List (ℕ × ℕ) := [(17710,2640),(17890,2668),(18100,2696),(18340,2728),(18630,2764),(18950,2807),(19280,2856),(19650,2905),(20060,2961),(20500,3023),(21010,3090),(21560,3165),(22180,3250),(22860,3342),(23310,3397),(23420,3413),(23570,3429),(23670,3446),(23700,3452),(23820,3469),(23980,3489),(24070,3502),(24160,3512),(24340,3538),(24540,3564),(24750,3594),(24930,3622),(25160,3651),(25410,3685),(25690,3721),(26010,3763),(26370,3807),(26800,3862),(27220,3925),(27660,3986),(28180,4051),(28740,4127),(29340,4208),(30050,4296),(30860,4401),(31740,4520),(31910,4545)]
def c688tree : CapTree := (.slab .leaf .leaf)
theorem c688 : PaidIndex 27 688 := by
  have sub : c688bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c688bounds.Sublist Caps73u10.bounds)
  exact c688tree.paid (domain := p73.wheel) (blocks := c688bounds) (fun c h => Caps73u10.sound c (sub h)) 27 688 (by decide +kernel)
def c689bounds : List (ℕ × ℕ) := [(17010,2549),(17140,2566),(17310,2586),(17510,2611),(17710,2640),(17910,2672),(18140,2702),(18400,2735),(18690,2776),(19010,2818),(19400,2868),(19820,2927),(20270,2990),(20790,3056),(21360,3135),(21980,3221),(22680,3313),(22730,3324),(23150,3380),(23200,3387),(23610,3440),(24150,3510),(24730,3591),(25330,3677),(26020,3765),(26050,3768),(26460,3817),(26700,3846),(26880,3876),(27310,3940),(27790,4003),(28350,4071),(28930,4155),(29610,4240),(30360,4340),(30720,4382)]
def c689tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c689 : PaidIndex 27 689 := by
  have sub : c689bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c689bounds.Sublist Caps73u10.bounds)
  exact c689tree.paid (domain := p73.wheel) (blocks := c689bounds) (fun c h => Caps73u10.sound c (sub h)) 27 689 (by decide +kernel)
def c690bounds : List (ℕ × ℕ) := [(16410,2465),(16500,2481),(16610,2494),(16740,2510),(16890,2531),(17050,2553),(17230,2577),(17450,2605),(17700,2638),(17960,2676),(18220,2715),(18540,2754),(18930,2803),(19320,2862),(19790,2921),(20280,2991),(20830,3066),(21470,3149),(21890,3210),(22160,3246),(22270,3261),(22360,3274),(22710,3319),(23180,3384),(23700,3452),(24280,3531),(24910,3618),(25050,3638),(25350,3679),(25620,3712),(25700,3724),(25720,3728),(26080,3774),(26570,3831),(27090,3903),(27630,3980),(28260,4059),(28920,4152),(29580,4240)]
def c690tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c690 : PaidIndex 27 690 := by
  have sub : c690bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c690bounds.Sublist Caps73u10.bounds)
  exact c690tree.paid (domain := p73.wheel) (blocks := c690bounds) (fun c h => Caps73u10.sound c (sub h)) 27 690 (by decide +kernel)
def c691bounds : List (ℕ × ℕ) := [(15840,2382),(16000,2400),(16150,2424),(16290,2446),(16420,2468),(16570,2486),(16740,2510),(16940,2535),(17140,2566),(17380,2596),(17640,2632),(17910,2672),(18210,2713),(18570,2759),(18980,2813),(19440,2875),(19930,2944),(20460,3018),(21130,3100),(21510,3155),(21550,3164),(21900,3212),(22340,3270),(22830,3336),(23380,3408),(23990,3491),(24160,3512),(24470,3556),(24670,3582),(24770,3599),(24850,3602),(25200,3657),(25590,3709),(26020,3765),(26560,3830),(27110,3908),(27690,3990),(28380,4076),(28480,4094)]
def c691tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c691 : PaidIndex 27 691 := by
  have sub : c691bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c691bounds.Sublist Caps73u10.bounds)
  exact c691tree.paid (domain := p73.wheel) (blocks := c691bounds) (fun c h => Caps73u10.sound c (sub h)) 27 691 (by decide +kernel)
def c692bounds : List (ℕ × ℕ) := [(15624,2304),(16132,2372),(16676,2449),(17316,2531),(18044,2629),(18860,2740),(19780,2864),(20408,2952),(20768,2994),(20884,3011),(21412,3081),(21996,3159),(22612,3245),(23352,3336),(24232,3445),(25148,3575),(26184,3710),(27372,3863),(27412,3869)]
def c692tree : CapTree := (.slab .leaf .leaf)
theorem c692 : PaidIndex 27 692 := by
  have sub : c692bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c692bounds.Sublist Caps73u4.bounds)
  exact c692tree.paid (domain := p73.wheel) (blocks := c692bounds) (fun c h => Caps73u4.sound c (sub h)) 27 692 (by decide +kernel)
def c693bounds : List (ℕ × ℕ) := [(15052,2231),(15552,2293),(16104,2370),(16732,2454),(17444,2549),(18268,2658),(19204,2783),(19700,2855),(20016,2893),(20160,2915),(20680,2985),(21292,3062),(21936,3151),(22664,3247),(23520,3355),(24512,3482),(25580,3629),(26392,3738)]
def c693tree : CapTree := (.slab .leaf .leaf)
theorem c693 : PaidIndex 27 693 := by
  have sub : c693bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c693bounds.Sublist Caps73u4.bounds)
  exact c693tree.paid (domain := p73.wheel) (blocks := c693bounds) (fun c h => Caps73u4.sound c (sub h)) 27 693 (by decide +kernel)
def c694bounds : List (ℕ × ℕ) := [(14520,2156),(14940,2216),(15448,2280),(16020,2357),(16652,2445),(17384,2541),(18220,2653),(18960,2756),(19188,2780),(19288,2798),(19404,2811),(19884,2877),(20376,2948),(20964,3021),(21636,3108),(22396,3208),(23240,3321),(24236,3446),(25288,3594),(25408,3606)]
def c694tree : CapTree := (.slab .leaf .leaf)
theorem c694 : PaidIndex 27 694 := by
  have sub : c694bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c694bounds.Sublist Caps73u4.bounds)
  exact c694tree.paid (domain := p73.wheel) (blocks := c694bounds) (fun c h => Caps73u4.sound c (sub h)) 27 694 (by decide +kernel)
def c695bounds : List (ℕ × ℕ) := [(14004,2083),(14428,2141),(14872,2205),(15396,2273),(15972,2353),(16620,2440),(17384,2541),(18260,2657),(18280,2661),(18592,2702),(18680,2715),(19160,2774),(19632,2846),(20160,2915),(20768,2994),(21452,3085),(22220,3186),(23064,3300),(24052,3426),(24460,3477)]
def c695tree : CapTree := (.slab .leaf .leaf)
theorem c695 : PaidIndex 27 695 := by
  have sub : c695bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c695bounds.Sublist Caps73u4.bounds)
  exact c695tree.paid (domain := p73.wheel) (blocks := c695bounds) (fun c h => Caps73u4.sound c (sub h)) 27 695 (by decide +kernel)
def c696bounds : List (ℕ × ℕ) := [(13508,2015),(13920,2070),(14376,2133),(14860,2203),(15420,2276),(16048,2363),(16772,2459),(17600,2570),(17620,2571),(17916,2613),(18000,2622),(18444,2680),(18900,2746),(19416,2814),(19956,2891),(20568,2971),(21292,3062),(22084,3170),(22960,3288),(23548,3359)]
def c696tree : CapTree := (.slab .leaf .leaf)
theorem c696 : PaidIndex 27 696 := by
  have sub : c696bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c696bounds.Sublist Caps73u4.bounds)
  exact c696tree.paid (domain := p73.wheel) (blocks := c696bounds) (fun c h => Caps73u4.sound c (sub h)) 27 696 (by decide +kernel)
def c697bounds : List (ℕ × ℕ) := [(13020,1947),(13380,1998),(13792,2054),(14252,2117),(14772,2188),(15336,2267),(15984,2354),(16708,2453),(16924,2482),(17264,2524),(17268,2525),(17644,2575),(18068,2631),(18544,2695),(19052,2766),(19596,2841),(20208,2923),(20920,3014),(21724,3120),(22592,3240),(22672,3248)]
def c697tree : CapTree := (.slab .leaf .leaf)
theorem c697 : PaidIndex 27 697 := by
  have sub : c697bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c697bounds.Sublist Caps73u4.bounds)
  exact c697tree.paid (domain := p73.wheel) (blocks := c697bounds) (fun c h => Caps73u4.sound c (sub h)) 27 697 (by decide +kernel)
def c698bounds : List (ℕ × ℕ) := [(12772,1914),(13128,1962),(13536,2017),(13980,2079),(14468,2148),(15000,2223),(15624,2304),(16328,2400),(16608,2438),(16644,2444),(16908,2479),(17264,2524),(17652,2577),(18104,2635),(18592,2702),(19164,2775),(19740,2859),(20368,2946),(21116,3040),(21828,3134)]
def c698tree : CapTree := (.slab .leaf .leaf)
theorem c698 : PaidIndex 27 698 := by
  have sub : c698bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c698bounds.Sublist Caps73u4.bounds)
  exact c698tree.paid (domain := p73.wheel) (blocks := c698bounds) (fun c h => Caps73u4.sound c (sub h)) 27 698 (by decide +kernel)
def c699bounds : List (ℕ × ℕ) := [(12516,1880),(12844,1923),(13184,1973),(13584,2023),(14028,2087),(14508,2154),(15040,2229),(15680,2310),(16268,2394),(16340,2401),(16544,2428),(16848,2469),(17208,2515),(17588,2568),(18024,2625),(18516,2690),(19008,2763),(19564,2837),(20188,2920),(20916,3013),(21416,3082)]
def c699tree : CapTree := (.slab .leaf .leaf)
theorem c699 : PaidIndex 27 699 := by
  have sub : c699bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c699bounds.Sublist Caps73u4.bounds)
  exact c699tree.paid (domain := p73.wheel) (blocks := c699bounds) (fun c h => Caps73u4.sound c (sub h)) 27 699 (by decide +kernel)
def c700bounds : List (ℕ × ℕ) := [(12112,1823),(12456,1870),(12844,1923),(13292,1983),(13780,2052),(14336,2127),(14924,2213),(15624,2304),(15724,2318),(16028,2358),(16040,2361),(16360,2404),(16732,2454),(17148,2510),(17632,2572),(18168,2645),(18784,2725),(19428,2817),(20152,2914),(20992,3023),(21012,3027)]
def c700tree : CapTree := (.slab .leaf .leaf)
theorem c700 : PaidIndex 27 700 := by
  have sub : c700bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c700bounds.Sublist Caps73u4.bounds)
  exact c700tree.paid (domain := p73.wheel) (blocks := c700bounds) (fun c h => Caps73u4.sound c (sub h)) 27 700 (by decide +kernel)
def c701bounds : List (ℕ × ℕ) := [(11684,1763),(12020,1808),(12368,1860),(12772,1914),(13216,1977),(13716,2045),(14312,2123),(14936,2215),(15120,2240),(15396,2273),(15460,2283),(15712,2315),(16048,2363),(16432,2413),(16860,2470),(17348,2535),(17900,2609),(18528,2692),(19224,2786),(19956,2891),(20228,2926)]
def c701tree : CapTree := (.slab .leaf .leaf)
theorem c701 : PaidIndex 27 701 := by
  have sub : c701bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c701bounds.Sublist Caps73u4.bounds)
  exact c701tree.paid (domain := p73.wheel) (blocks := c701bounds) (fun c h => Caps73u4.sound c (sub h)) 27 701 (by decide +kernel)
def c702bounds : List (ℕ × ℕ) := [(11244,1704),(11524,1742),(11824,1786),(12200,1832),(12608,1891),(13072,1954),(13592,2026),(14184,2106),(14564,2162),(14796,2193),(14840,2198),(14900,2210),(15028,2228),(15316,2263),(15632,2306),(15984,2354),(16392,2407),(16840,2468),(17360,2536),(17924,2614),(18572,2699),(19284,2797),(19476,2827)]
def c702tree : CapTree := (.slab .leaf .leaf)
theorem c702 : PaidIndex 27 702 := by
  have sub : c702bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c702bounds.Sublist Caps73u4.bounds)
  exact c702tree.paid (domain := p73.wheel) (blocks := c702bounds) (fun c h => Caps73u4.sound c (sub h)) 27 702 (by decide +kernel)
def c703bounds : List (ℕ × ℕ) := [(10852,1650),(11120,1688),(11428,1730),(11760,1777),(12188,1829),(12628,1896),(13144,1964),(13712,2044),(14068,2091),(14328,2126),(14360,2130),(14580,2165),(14860,2203),(15192,2246),(15564,2296),(15948,2352),(16412,2410),(16912,2480),(17500,2556),(18168,2645),(18748,2721)]
def c703tree : CapTree := (.slab .leaf .leaf)
theorem c703 : PaidIndex 27 703 := by
  have sub : c703bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c703bounds.Sublist Caps73u4.bounds)
  exact c703tree.paid (domain := p73.wheel) (blocks := c703bounds) (fun c h => Caps73u4.sound c (sub h)) 27 703 (by decide +kernel)
def c704bounds : List (ℕ × ℕ) := [(10504,1597),(10780,1639),(11088,1682),(11428,1730),(11820,1784),(12292,1845),(12812,1918),(13384,2000),(13580,2022),(13836,2059),(13840,2060),(14112,2098),(14424,2140),(14748,2187),(15092,2236),(15520,2289),(15984,2354),(16508,2424),(17084,2503),(17736,2591),(18052,2630)]
def c704tree : CapTree := (.slab .leaf .leaf)
theorem c704 : PaidIndex 27 704 := by
  have sub : c704bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c704bounds.Sublist Caps73u4.bounds)
  exact c704tree.paid (domain := p73.wheel) (blocks := c704bounds) (fun c h => Caps73u4.sound c (sub h)) 27 704 (by decide +kernel)
def c705bounds : List (ℕ × ℕ) := [(10100,1544),(10372,1579),(10680,1621),(11008,1670),(11372,1721),(11760,1777),(12252,1839),(12804,1916),(13064,1953),(13308,1985),(13336,1991),(13580,2022),(13864,2063),(14184,2106),(14508,2154),(14868,2204),(15276,2259),(15756,2321),(16268,2394),(16868,2472),(17380,2541)]
def c705tree : CapTree := (.slab .leaf .leaf)
theorem c705 : PaidIndex 27 705 := by
  have sub : c705bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c705bounds.Sublist Caps73u4.bounds)
  exact c705tree.paid (domain := p73.wheel) (blocks := c705bounds) (fun c h => Caps73u4.sound c (sub h)) 27 705 (by decide +kernel)
def c706bounds : List (ℕ × ℕ) := [(9768,1494),(10012,1532),(10308,1570),(10644,1616),(11000,1669),(11400,1725),(11848,1788),(12360,1858),(12568,1887),(12780,1915),(12852,1924),(13024,1948),(13308,1985),(13612,2028),(13952,2074),(14328,2126),(14724,2183),(15168,2244),(15692,2312),(16252,2391),(16732,2454)]
def c706tree : CapTree := (.slab .leaf .leaf)
theorem c706 : PaidIndex 27 706 := by
  have sub : c706bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c706bounds.Sublist Caps73u4.bounds)
  exact c706tree.paid (domain := p73.wheel) (blocks := c706bounds) (fun c h => Caps73u4.sound c (sub h)) 27 706 (by decide +kernel)
def c707bounds : List (ℕ × ℕ) := [(9420,1448),(9704,1484),(9984,1528),(10340,1573),(10720,1629),(11132,1689),(11600,1753),(12152,1827),(12368,1860),(12388,1861),(12616,1893),(12908,1931),(13200,1975),(13552,2020),(13952,2074),(14388,2135),(14856,2202),(15400,2274),(16020,2357),(16108,2372)]
def c707tree : CapTree := (.slab .leaf .leaf)
theorem c707 : PaidIndex 27 707 := by
  have sub : c707bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c707bounds.Sublist Caps73u4.bounds)
  exact c707tree.paid (domain := p73.wheel) (blocks := c707bounds) (fun c h => Caps73u4.sound c (sub h)) 27 707 (by decide +kernel)
def c708bounds : List (ℕ × ℕ) := [(9060,1397),(9280,1429),(9528,1463),(9816,1502),(10120,1548),(10480,1596),(10888,1653),(11344,1717),(11684,1763),(11860,1789),(11888,1790),(11940,1799),(12104,1821),(12348,1855),(12612,1892),(12912,1932),(13232,1978),(13604,2027),(14016,2084),(14468,2148),(14944,2217),(15508,2288)]
def c708tree : CapTree := (.slab .leaf .leaf)
theorem c708 : PaidIndex 27 708 := by
  have sub : c708bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c708bounds.Sublist Caps73u4.bounds)
  exact c708tree.paid (domain := p73.wheel) (blocks := c708bounds) (fun c h => Caps73u4.sound c (sub h)) 27 708 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨684, c684⟩,⟨686, c686⟩,⟨687, c687⟩,⟨688, c688⟩,⟨689, c689⟩,⟨690, c690⟩,⟨691, c691⟩,⟨692, c692⟩,⟨693, c693⟩,⟨694, c694⟩,⟨695, c695⟩,⟨696, c696⟩,⟨697, c697⟩,⟨698, c698⟩,⟨699, c699⟩,⟨700, c700⟩,⟨701, c701⟩,⟨702, c702⟩,⟨703, c703⟩,⟨704, c704⟩,⟨705, c705⟩,⟨706, c706⟩,⟨707, c707⟩,⟨708, c708⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow27Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow27Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c709bounds : List (ℕ × ℕ) := [(8792,1356),(9004,1394),(9264,1427),(9568,1468),(9944,1517),(10356,1576),(10820,1642),(11268,1708),(11328,1715),(11460,1735),(11508,1740),(11688,1764),(11940,1799),(12252,1839),(12568,1887),(12944,1936),(13356,1994),(13820,2057),(14340,2128),(14896,2209),(14928,2214)]
def c709tree : CapTree := (.slab .leaf .leaf)
theorem c709 : PaidIndex 27 709 := by
  have sub : c709bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c709bounds.Sublist Caps73u4.bounds)
  exact c709tree.paid (domain := p73.wheel) (blocks := c709bounds) (fun c h => Caps73u4.sound c (sub h)) 27 709 (by decide +kernel)
def c710bounds : List (ℕ × ℕ) := [(8448,1309),(8672,1339),(8908,1375),(9156,1412),(9440,1452),(9784,1497),(10152,1551),(10596,1610),(10836,1645),(11000,1669),(11076,1680),(11088,1682),(11184,1695),(11380,1723),(11600,1753),(11844,1787),(12120,1824),(12436,1867),(12804,1916),(13184,1973),(13640,2031),(14128,2101),(14372,2133)]
def c710tree : CapTree := (.slab .leaf .leaf)
theorem c710 : PaidIndex 27 710 := by
  have sub : c710bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c710bounds.Sublist Caps73u4.bounds)
  exact c710tree.paid (domain := p73.wheel) (blocks := c710bounds) (fun c h => Caps73u4.sound c (sub h)) 27 710 (by decide +kernel)
def c711bounds : List (ℕ × ℕ) := [(8152,1269),(8380,1299),(8640,1335),(8916,1377),(9240,1421),(9604,1473),(10008,1531),(10476,1595),(10680,1621),(10688,1623),(10892,1654),(11116,1687),(11372,1721),(11648,1761),(11980,1804),(12348,1855),(12760,1912),(13200,1975),(13712,2044),(13836,2059)]
def c711tree : CapTree := (.slab .leaf .leaf)
theorem c711 : PaidIndex 27 711 := by
  have sub : c711bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c711bounds.Sublist Caps73u4.bounds)
  exact c711tree.paid (domain := p73.wheel) (blocks := c711bounds) (fun c h => Caps73u4.sound c (sub h)) 27 711 (by decide +kernel)
def c712bounds : List (ℕ × ℕ) := [(7872,1226),(8072,1256),(8288,1288),(8536,1322),(8824,1362),(9128,1408),(9480,1456),(9900,1511),(10064,1538),(10228,1560),(10300,1569),(10420,1585),(10632,1615),(10844,1648),(11084,1681),(11356,1718),(11640,1759),(11980,1804),(12356,1857),(12780,1915),(13248,1981),(13320,1987)]
def c712tree : CapTree := (.slab .leaf .leaf)
theorem c712 : PaidIndex 27 712 := by
  have sub : c712bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c712bounds.Sublist Caps73u4.bounds)
  exact c712tree.paid (domain := p73.wheel) (blocks := c712bounds) (fun c h => Caps73u4.sound c (sub h)) 27 712 (by decide +kernel)
def c713bounds : List (ℕ × ℕ) := [(7604,1187),(7804,1217),(8028,1250),(8260,1285),(8540,1323),(8856,1367),(9212,1418),(9632,1475),(9732,1488),(9920,1514),(9928,1515),(10092,1543),(10308,1570),(10568,1604),(10828,1644),(11104,1685),(11424,1728),(11760,1777),(12192,1830),(12660,1897),(12824,1921)]
def c713tree : CapTree := (.slab .leaf .leaf)
theorem c713 : PaidIndex 27 713 := by
  have sub : c713bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c713bounds.Sublist Caps73u4.bounds)
  exact c713tree.paid (domain := p73.wheel) (blocks := c713bounds) (fun c h => Caps73u4.sound c (sub h)) 27 713 (by decide +kernel)
def c714bounds : List (ℕ × ℕ) := [(7428,1166),(7620,1189),(7836,1220),(8064,1255),(8320,1291),(8620,1332),(8944,1380),(9300,1432),(9520,1461),(9568,1468),(9688,1481),(9868,1507),(10052,1535),(10252,1564),(10476,1595),(10724,1630),(10996,1668),(11296,1711),(11620,1757),(12020,1808),(12348,1855)]
def c714tree : CapTree := (.slab .leaf .leaf)
theorem c714 : PaidIndex 27 714 := by
  have sub : c714bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c714bounds.Sublist Caps73u4.bounds)
  exact c714tree.paid (domain := p73.wheel) (blocks := c714bounds) (fun c h => Caps73u4.sound c (sub h)) 27 714 (by decide +kernel)
def c715bounds : List (ℕ × ℕ) := [(7284,1146),(7460,1167),(7660,1196),(7888,1228),(8120,1264),(8392,1301),(8712,1345),(9036,1396),(9328,1436),(9392,1445),(9452,1453),(9600,1472),(9768,1494),(9960,1521),(10152,1551),(10380,1581),(10644,1616),(10912,1658),(11204,1699),(11552,1745),(11940,1799),(12116,1824)]
def c715tree : CapTree := (.slab .leaf .leaf)
theorem c715 : PaidIndex 27 715 := by
  have sub : c715bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c715bounds.Sublist Caps73u4.bounds)
  exact c715tree.paid (domain := p73.wheel) (blocks := c715bounds) (fun c h => Caps73u4.sound c (sub h)) 27 715 (by decide +kernel)
def c716bounds : List (ℕ × ℕ) := [(7060,1112),(7232,1138),(7428,1166),(7672,1198),(7948,1237),(8236,1281),(8600,1328),(8976,1387),(9000,1392),(9140,1410),(9220,1420),(9300,1432),(9484,1457),(9716,1486),(9960,1521),(10228,1560),(10548,1602),(10884,1652),(11256,1705),(11684,1763),(11888,1790)]
def c716tree : CapTree := (.slab .leaf .leaf)
theorem c716 : PaidIndex 27 716 := by
  have sub : c716bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c716bounds.Sublist Caps73u4.bounds)
  exact c716tree.paid (domain := p73.wheel) (blocks := c716bounds) (fun c h => Caps73u4.sound c (sub h)) 27 716 (by decide +kernel)
def c717bounds : List (ℕ × ℕ) := [(6812,1076),(6984,1101),(7156,1128),(7340,1156),(7600,1186),(7888,1228),(8196,1275),(8544,1324),(8704,1344),(8852,1366),(8888,1372),(8988,1390),(9144,1411),(9328,1436),(9532,1464),(9784,1497),(10056,1536),(10372,1579),(10716,1627),(11088,1682),(11444,1733)]
def c717tree : CapTree := (.slab .leaf .leaf)
theorem c717 : PaidIndex 27 717 := by
  have sub : c717bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c717bounds.Sublist Caps73u4.bounds)
  exact c717tree.paid (domain := p73.wheel) (blocks := c717bounds) (fun c h => Caps73u4.sound c (sub h)) 27 717 (by decide +kernel)
def c718bounds : List (ℕ × ℕ) := [(6568,1041),(6744,1065),(6936,1093),(7132,1124),(7340,1156),(7620,1189),(7940,1235),(8272,1287),(8384,1300),(8528,1320),(8564,1326),(8700,1343),(8868,1370),(9060,1397),(9264,1427),(9504,1459),(9784,1497),(10080,1540),(10432,1588),(10824,1643),(11016,1671)]
def c718tree : CapTree := (.slab .leaf .leaf)
theorem c718 : PaidIndex 27 718 := by
  have sub : c718bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c718bounds.Sublist Caps73u4.bounds)
  exact c718tree.paid (domain := p73.wheel) (blocks := c718bounds) (fun c h => Caps73u4.sound c (sub h)) 27 718 (by decide +kernel)
def c719bounds : List (ℕ × ℕ) := [(6336,1006),(6484,1028),(6644,1052),(6832,1078),(7036,1109),(7260,1142),(7516,1177),(7836,1220),(8052,1254),(8172,1270),(8184,1272),(8256,1284),(8300,1289),(8448,1309),(8620,1332),(8804,1359),(8980,1388),(9196,1416),(9432,1450),(9728,1487),(10020,1534),(10376,1580),(10608,1611)]
def c719tree : CapTree := (.slab .leaf .leaf)
theorem c719 : PaidIndex 27 719 := by
  have sub : c719bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c719bounds.Sublist Caps73u4.bounds)
  exact c719tree.paid (domain := p73.wheel) (blocks := c719bounds) (fun c h => Caps73u4.sound c (sub h)) 27 719 (by decide +kernel)
def c720bounds : List (ℕ × ℕ) := [(6104,973),(6264,994),(6432,1020),(6612,1047),(6812,1076),(7036,1109),(7268,1145),(7580,1183),(7776,1211),(7896,1229),(7924,1234),(7956,1238),(8024,1249),(8152,1269),(8300,1289),(8480,1313),(8688,1341),(8904,1374),(9128,1408),(9384,1444),(9704,1484),(10052,1535),(10212,1558)]
def c720tree : CapTree := (.slab .leaf .leaf)
theorem c720 : PaidIndex 27 720 := by
  have sub : c720bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c720bounds.Sublist Caps73u4.bounds)
  exact c720tree.paid (domain := p73.wheel) (blocks := c720bounds) (fun c h => Caps73u4.sound c (sub h)) 27 720 (by decide +kernel)
def c721bounds : List (ℕ × ℕ) := [(5916,943),(6060,967),(6224,990),(6416,1017),(6624,1048),(6864,1082),(7116,1122),(7404,1163),(7500,1173),(7628,1191),(7668,1197),(7776,1211),(7940,1235),(8100,1261),(8268,1286),(8480,1313),(8724,1347),(8964,1384),(9244,1423),(9568,1468),(9832,1505)]
def c721tree : CapTree := (.slab .leaf .leaf)
theorem c721 : PaidIndex 27 721 := by
  have sub : c721bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c721bounds.Sublist Caps73u4.bounds)
  exact c721tree.paid (domain := p73.wheel) (blocks := c721bounds) (fun c h => Caps73u4.sound c (sub h)) 27 721 (by decide +kernel)
def c722bounds : List (ℕ × ℕ) := [(5688,910),(5824,930),(5988,952),(6144,979),(6316,1004),(6520,1033),(6748,1066),(6996,1103),(7188,1131),(7260,1142),(7264,1143),(7324,1153),(7392,1161),(7404,1163),(7512,1176),(7648,1193),(7800,1215),(7960,1239),(8120,1264),(8304,1290),(8520,1319),(8760,1353),(9000,1392),(9288,1430),(9464,1455)]
def c722tree : CapTree := (.slab .leaf .leaf)
theorem c722 : PaidIndex 27 722 := by
  have sub : c722bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c722bounds.Sublist Caps73u4.bounds)
  exact c722tree.paid (domain := p73.wheel) (blocks := c722bounds) (fun c h => Caps73u4.sound c (sub h)) 27 722 (by decide +kernel)
def c723bounds : List (ℕ × ℕ) := [(5488,884),(5644,904),(5824,930),(6020,959),(6232,991),(6480,1026),(6752,1067),(6972,1098),(7060,1112),(7084,1116),(7124,1123),(7200,1133),(7320,1151),(7488,1171),(7672,1198),(7888,1228),(8104,1262),(8344,1297),(8640,1335),(8960,1383),(9112,1406)]
def c723tree : CapTree := (.slab .leaf .leaf)
theorem c723 : PaidIndex 27 723 := by
  have sub : c723bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c723bounds.Sublist Caps73u4.bounds)
  exact c723tree.paid (domain := p73.wheel) (blocks := c723bounds) (fun c h => Caps73u4.sound c (sub h)) 27 723 (by decide +kernel)
def c724bounds : List (ℕ × ℕ) := [(5284,855),(5392,872),(5532,889),(5724,913),(5940,945),(6164,981),(6420,1018),(6696,1060),(6724,1061),(6844,1079),(6864,1082),(6972,1098),(7096,1118),(7232,1138),(7364,1160),(7572,1181),(7800,1215),(8040,1251),(8304,1290),(8620,1332),(8772,1356)]
def c724tree : CapTree := (.slab .leaf .leaf)
theorem c724 : PaidIndex 27 724 := by
  have sub : c724bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c724bounds.Sublist Caps73u4.bounds)
  exact c724tree.paid (domain := p73.wheel) (blocks := c724bounds) (fun c h => Caps73u4.sound c (sub h)) 27 724 (by decide +kernel)
def c725bounds : List (ℕ × ℕ) := [(5124,828),(5260,850),(5392,872),(5556,893),(5760,921),(6000,955),(6268,995),(6480,1026),(6560,1039),(6584,1044),(6616,1048),(6724,1061),(6872,1083),(7024,1107),(7192,1132),(7360,1159),(7600,1186),(7864,1225),(8140,1267),(8444,1308)]
def c725tree : CapTree := (.slab .leaf .leaf)
theorem c725 : PaidIndex 27 725 := by
  have sub : c725bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c725bounds.Sublist Caps73u4.bounds)
  exact c725tree.paid (domain := p73.wheel) (blocks := c725bounds) (fun c h => Caps73u4.sound c (sub h)) 27 725 (by decide +kernel)
def c726bounds : List (ℕ × ℕ) := [(4928,800),(5040,818),(5168,836),(5308,858),(5448,880),(5644,904),(5868,937),(6112,974),(6232,991),(6328,1005),(6376,1011),(6432,1020),(6556,1037),(6680,1057),(6820,1077),(6980,1100),(7148,1126),(7324,1153),(7572,1181),(7840,1221),(8120,1264),(8132,1266)]
def c726tree : CapTree := (.slab .leaf .leaf)
theorem c726 : PaidIndex 27 726 := by
  have sub : c726bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c726bounds.Sublist Caps73u4.bounds)
  exact c726tree.paid (domain := p73.wheel) (blocks := c726bounds) (fun c h => Caps73u4.sound c (sub h)) 27 726 (by decide +kernel)
def c727bounds : List (ℕ × ℕ) := [(4772,775),(4904,795),(5024,817),(5176,837),(5344,862),(5532,889),(5764,922),(6012,958),(6024,960),(6104,973),(6144,979),(6216,988),(6336,1006),(6480,1026),(6628,1049),(6792,1073),(6976,1099),(7168,1129),(7364,1160),(7636,1192),(7828,1218)]
def c727tree : CapTree := (.slab .leaf .leaf)
theorem c727 : PaidIndex 27 727 := by
  have sub : c727bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c727bounds.Sublist Caps73u4.bounds)
  exact c727tree.paid (domain := p73.wheel) (blocks := c727bounds) (fun c h => Caps73u4.sound c (sub h)) 27 727 (by decide +kernel)
def c728bounds : List (ℕ × ℕ) := [(4620,748),(4732,770),(4840,788),(4968,806),(5124,828),(5280,853),(5448,880),(5676,908),(5784,924),(5860,936),(5924,945),(5964,949),(6048,965),(6144,979),(6268,995),(6408,1015),(6556,1037),(6724,1061),(6892,1088),(7084,1116),(7288,1147),(7532,1180),(7536,1181)]
def c728tree : CapTree := (.slab .leaf .leaf)
theorem c728 : PaidIndex 27 728 := by
  have sub : c728bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c728bounds.Sublist Caps73u4.bounds)
  exact c728tree.paid (domain := p73.wheel) (blocks := c728bounds) (fun c h => Caps73u4.sound c (sub h)) 27 728 (by decide +kernel)
def c729bounds : List (ℕ × ℕ) := [(4424,721),(4528,740),(4644,757),(4776,776),(4924,799),(5068,823),(5248,847),(5436,878),(5556,893),(5640,903),(5684,909),(5708,911),(5736,916),(5828,932),(5952,947),(6060,967),(6192,985),(6336,1006),(6500,1029),(6676,1056),(6876,1084),(7088,1117),(7256,1141)]
def c729tree : CapTree := (.slab .leaf .leaf)
theorem c729 : PaidIndex 27 729 := by
  have sub : c729bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c729bounds.Sublist Caps73u4.bounds)
  exact c729tree.paid (domain := p73.wheel) (blocks := c729bounds) (fun c h => Caps73u4.sound c (sub h)) 27 729 (by decide +kernel)
def c730bounds : List (ℕ × ℕ) := [(4356,711),(4440,727),(4540,742),(4652,759),(4792,778),(4932,801),(5108,825),(5280,853),(5432,877),(5480,882),(5484,883),(5500,887),(5532,889),(5608,899),(5708,911),(5808,927),(5920,944),(6036,962),(6164,981),(6300,1001),(6468,1024),(6640,1051),(6844,1079),(6984,1101)]
def c730tree : CapTree := (.slab .leaf .leaf)
theorem c730 : PaidIndex 27 730 := by
  have sub : c730bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c730bounds.Sublist Caps73u4.bounds)
  exact c730tree.paid (domain := p73.wheel) (blocks := c730bounds) (fun c h => Caps73u4.sound c (sub h)) 27 730 (by decide +kernel)
def c731bounds : List (ℕ × ℕ) := [(4330,701),(4470,726),(4643,750),(4822,779),(5032,809),(5280,844),(5399,863),(5420,864),(5570,883),(5732,908),(5910,934),(6102,963),(6336,994),(6582,1033),(6852,1073)]
def c731tree : CapTree := (.slab .leaf .leaf)
theorem c731 : PaidIndex 27 731 := by
  have sub : c731bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c731bounds.Sublist Caps73u1.bounds)
  exact c731tree.paid (domain := p73.wheel) (blocks := c731bounds) (fun c h => Caps73u1.sound c (sub h)) 27 731 (by decide +kernel)
def c732bounds : List (ℕ × ℕ) := [(4170,679),(4334,702),(4500,730),(4710,758),(4928,793),(5184,830),(5228,836),(5300,849),(5348,855),(5496,875),(5682,899),(5882,930),(6098,962),(6354,997),(6640,1040),(6723,1052)]
def c732tree : CapTree := (.slab .leaf .leaf)
theorem c732 : PaidIndex 27 732 := by
  have sub : c732bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c732bounds.Sublist Caps73u1.bounds)
  exact c732tree.paid (domain := p73.wheel) (blocks := c732bounds) (fun c h => Caps73u1.sound c (sub h)) 27 732 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨709, c709⟩,⟨710, c710⟩,⟨711, c711⟩,⟨712, c712⟩,⟨713, c713⟩,⟨714, c714⟩,⟨715, c715⟩,⟨716, c716⟩,⟨717, c717⟩,⟨718, c718⟩,⟨719, c719⟩,⟨720, c720⟩,⟨721, c721⟩,⟨722, c722⟩,⟨723, c723⟩,⟨724, c724⟩,⟨725, c725⟩,⟨726, c726⟩,⟨727, c727⟩,⟨728, c728⟩,⟨729, c729⟩,⟨730, c730⟩,⟨731, c731⟩,⟨732, c732⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow27Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow27Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c733bounds : List (ℕ × ℕ) := [(3920,640),(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4326,700),(4382,711),(4436,720),(4500,730),(4580,740),(4652,753),(4734,765),(4822,779),(4928,793),(5042,811),(5180,829),(5324,852),(5502,876),(5720,905),(5964,941),(6256,981),(6472,1014)]
def c733tree : CapTree := .leaf
theorem c733 : PaidIndex 27 733 := by
  have sub : c733bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c733bounds.Sublist Caps73u1.bounds)
  exact c733tree.paid (domain := p73.wheel) (blocks := c733bounds) (fun c h => Caps73u1.sound c (sub h)) 27 733 (by decide +kernel)
def c734bounds : List (ℕ × ℕ) := [(3780,618),(3792,622),(3804,624),(3820,626),(3842,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5880,929),(6152,968),(6231,979)]
def c734tree : CapTree := .leaf
theorem c734 : PaidIndex 27 734 := by
  have sub : c734bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c734bounds.Sublist Caps73u1.bounds)
  exact c734tree.paid (domain := p73.wheel) (blocks := c734bounds) (fun c h => Caps73u1.sound c (sub h)) 27 734 (by decide +kernel)
def c735bounds : List (ℕ × ℕ) := [(3744,614),(3894,635),(4036,660),(4206,684),(4396,713),(4626,745),(4652,753),(4740,766),(4745,768),(4842,781),(4958,798),(5090,817),(5250,839),(5424,865),(5646,894),(5882,930),(5999,947)]
def c735tree : CapTree := (.slab .leaf .leaf)
theorem c735 : PaidIndex 27 735 := by
  have sub : c735bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c735bounds.Sublist Caps73u1.bounds)
  exact c735tree.paid (domain := p73.wheel) (blocks := c735bounds) (fun c h => Caps73u1.sound c (sub h)) 27 735 (by decide +kernel)
def c736bounds : List (ℕ × ℕ) := [(3612,594),(3744,614),(3894,635),(4044,662),(4230,687),(4430,719),(4494,728),(4573,740),(4606,742),(4714,760),(4822,779),(4950,796),(5102,818),(5268,843),(5462,870),(5698,902),(5775,917)]
def c736tree : CapTree := (.slab .leaf .leaf)
theorem c736 : PaidIndex 27 736 := by
  have sub : c736bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c736bounds.Sublist Caps73u1.bounds)
  exact c736tree.paid (domain := p73.wheel) (blocks := c736bounds) (fun c h => Caps73u1.sound c (sub h)) 27 736 (by decide +kernel)
def c737bounds : List (ℕ × ℕ) := [(3500,576),(3632,598),(3788,621),(3966,647),(4164,678),(4346,705),(4386,712),(4407,715),(4436,720),(4552,737),(4686,756),(4806,777),(4958,798),(5130,823),(5324,852),(5560,883)]
def c737tree : CapTree := (.slab .leaf .leaf)
theorem c737 : PaidIndex 27 737 := by
  have sub : c737bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c737bounds.Sublist Caps73u1.bounds)
  exact c737tree.paid (domain := p73.wheel) (blocks := c737bounds) (fun c h => Caps73u1.sound c (sub h)) 27 737 (by decide +kernel)
def c738bounds : List (ℕ × ℕ) := [(3347,556),(3456,573),(3576,591),(3716,612),(3894,635),(4070,666),(4172,680),(4248,692),(4276,694),(4382,711),(4496,729),(4632,747),(4772,770),(4928,793),(5112,819),(5310,850),(5353,857)]
def c738tree : CapTree := (.slab .leaf .leaf)
theorem c738 : PaidIndex 27 738 := by
  have sub : c738bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c738bounds.Sublist Caps73u1.bounds)
  exact c738tree.paid (domain := p73.wheel) (blocks := c738bounds) (fun c h => Caps73u1.sound c (sub h)) 27 738 (by decide +kernel)
def c739bounds : List (ℕ × ℕ) := [(3236,539),(3347,556),(3462,575),(3618,595),(3792,622),(3995,652),(4032,659),(4094,670),(4116,673),(4230,687),(4356,706),(4482,727),(4636,748),(4794,774),(4974,801),(5153,828)]
def c739tree : CapTree := (.slab .leaf .leaf)
theorem c739 : PaidIndex 27 739 := by
  have sub : c739bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c739bounds.Sublist Caps73u1.bounds)
  exact c739tree.paid (domain := p73.wheel) (blocks := c739bounds) (fun c h => Caps73u1.sound c (sub h)) 27 739 (by decide +kernel)
def c740bounds : List (ℕ × ℕ) := [(3131,520),(3236,539),(3347,556),(3500,576),(3660,602),(3862,630),(3894,635),(3945,644),(3976,651),(4066,665),(4172,680),(4310,698),(4436,720),(4606,742),(4772,770),(4958,798),(4961,800)]
def c740tree : CapTree := (.slab .leaf .leaf)
theorem c740 : PaidIndex 27 740 := by
  have sub : c740bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c740bounds.Sublist Caps73u1.bounds)
  exact c740tree.paid (domain := p73.wheel) (blocks := c740bounds) (fun c h => Caps73u1.sound c (sub h)) 27 740 (by decide +kernel)
def c741bounds : List (ℕ × ℕ) := [(2946,491),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4710,758),(4776,771)]
def c741tree : CapTree := .leaf
theorem c741 : PaidIndex 27 741 := by
  have sub : c741bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps73u1.bounds)
  exact c741tree.paid (domain := p73.wheel) (blocks := c741bounds) (fun c h => Caps73u1.sound c (sub h)) 27 741 (by decide +kernel)
def c742bounds : List (ℕ × ℕ) := [(2924,487),(3034,506),(3150,524),(3278,545),(3416,567),(3576,591),(3612,594),(3665,603),(3684,607),(3782,619),(3894,635),(3998,654),(4112,672),(4246,690),(4400,714),(4580,740),(4598,742)]
def c742tree : CapTree := (.slab .leaf .leaf)
theorem c742 : PaidIndex 27 742 := by
  have sub : c742bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps73u1.bounds)
  exact c742tree.paid (domain := p73.wheel) (blocks := c742bounds) (fun c h => Caps73u1.sound c (sub h)) 27 742 (by decide +kernel)
def c743bounds : List (ℕ × ℕ) := [(2816,473),(2940,490),(3084,512),(3216,537),(3360,560),(3462,575),(3532,584),(3542,585),(3638,599),(3750,615),(3890,634),(4026,658),(4176,681),(4356,706),(4427,717)]
def c743tree : CapTree := (.slab .leaf .leaf)
theorem c743 : PaidIndex 27 743 := by
  have sub : c743bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps73u1.bounds)
  exact c743tree.paid (domain := p73.wheel) (blocks := c743bounds) (fun c h => Caps73u1.sound c (sub h)) 27 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(2716,459),(2826,475),(2960,494),(3116,518),(3278,545),(3347,556),(3404,566),(3428,569),(3520,582),(3632,598),(3766,617),(3920,640),(4070,666),(4254,692),(4262,694)]
def c744tree : CapTree := (.slab .leaf .leaf)
theorem c744 : PaidIndex 27 744 := by
  have sub : c744bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps73u1.bounds)
  exact c744tree.paid (domain := p73.wheel) (blocks := c744bounds) (fun c h => Caps73u1.sound c (sub h)) 27 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(2552,432),(2568,435),(2590,438),(2604,442),(2618,444),(2636,446),(2650,450),(2674,452),(2694,456),(2716,459),(2746,463),(2780,468),(2820,474),(2874,481),(2940,490),(3000,501),(3084,512),(3152,526),(3222,538),(3320,550),(3410,566),(3520,582),(3648,600),(3792,622),(3966,647),(4103,670)]
def c745tree : CapTree := .leaf
theorem c745 : PaidIndex 27 745 := by
  have sub : c745bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps73u1.bounds)
  exact c745tree.paid (domain := p73.wheel) (blocks := c745bounds) (fun c h => Caps73u1.sound c (sub h)) 27 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(2496,425),(2506,427),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(3950,645)]
def c746tree : CapTree := .leaf
theorem c746 : PaidIndex 27 746 := by
  have sub : c746bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps73u1.bounds)
  exact c746tree.paid (domain := p73.wheel) (blocks := c746bounds) (fun c h => Caps73u1.sound c (sub h)) 27 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(2466,417),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3876,632)]
def c747tree : CapTree := .leaf
theorem c747 : PaidIndex 27 747 := by
  have sub : c747bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps73u1.bounds)
  exact c747tree.paid (domain := p73.wheel) (blocks := c747bounds) (fun c h => Caps73u1.sound c (sub h)) 27 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(2370,402),(2386,405),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3803,624)]
def c748tree : CapTree := .leaf
theorem c748 : PaidIndex 27 748 := by
  have sub : c748bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps73u1.bounds)
  exact c748tree.paid (domain := p73.wheel) (blocks := c748bounds) (fun c h => Caps73u1.sound c (sub h)) 27 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(2296,390),(2322,394),(2342,398),(2370,402),(2390,406),(2436,410),(2476,418),(2496,425),(2526,428),(2556,433),(2590,438),(2618,444),(2646,449),(2686,454),(2736,461),(2792,469),(2846,479),(2928,488),(3002,502),(3102,515),(3182,532),(3282,546),(3390,563),(3520,582),(3661,603)]
def c749tree : CapTree := .leaf
theorem c749 : PaidIndex 27 749 := by
  have sub : c749bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps73u1.bounds)
  exact c749tree.paid (domain := p73.wheel) (blocks := c749bounds) (fun c h => Caps73u1.sound c (sub h)) 27 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(2284,388),(2386,405),(2490,423),(2602,441),(2736,461),(2798,470),(2830,477),(2880,482),(2982,496),(3086,513),(3180,531),(3290,548),(3410,566),(3525,583)]
def c750tree : CapTree := (.slab .leaf .leaf)
theorem c750 : PaidIndex 27 750 := by
  have sub : c750bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps73u1.bounds)
  exact c750tree.paid (domain := p73.wheel) (blocks := c750bounds) (fun c h => Caps73u1.sound c (sub h)) 27 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(2120,365),(2126,366),(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2436,410),(2483,420),(2528,429),(2586,437),(2640,447),(2694,456),(2772,466),(2846,479),(2948,492),(3066,510),(3170,530),(3290,548),(3393,564)]
def c751tree : CapTree := .leaf
theorem c751 : PaidIndex 27 751 := by
  have sub : c751bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps73u1.bounds)
  exact c751tree.paid (domain := p73.wheel) (blocks := c751bounds) (fun c h => Caps73u1.sound c (sub h)) 27 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(2116,364),(2194,377),(2310,391),(2444,412),(2582,436),(2594,439),(2629,445),(2646,449),(2712,458),(2798,470),(2906,485),(3010,503),(3131,520),(3260,542),(3267,544)]
def c752tree : CapTree := (.slab .leaf .leaf)
theorem c752 : PaidIndex 27 752 := by
  have sub : c752bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps73u1.bounds)
  exact c752tree.paid (domain := p73.wheel) (blocks := c752bounds) (fun c h => Caps73u1.sound c (sub h)) 27 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(2024,353),(2102,363),(2194,377),(2322,394),(2466,417),(2502,426),(2534,431),(2582,436),(2650,450),(2740,462),(2840,478),(2972,495),(3116,518),(3145,524)]
def c753tree : CapTree := (.slab .leaf .leaf)
theorem c753 : PaidIndex 27 753 := by
  have sub : c753bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps73u1.bounds)
  exact c753tree.paid (domain := p73.wheel) (blocks := c753bounds) (fun c h => Caps73u1.sound c (sub h)) 27 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(1966,342),(2034,354),(2126,366),(2246,383),(2386,405),(2442,412),(2444,412),(2526,428),(2604,442),(2694,456),(2808,472),(2948,492),(3028,506)]
def c754tree : CapTree := (.slab .leaf .leaf)
theorem c754 : PaidIndex 27 754 := by
  have sub : c754bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps73u1.bounds)
  exact c754tree.paid (domain := p73.wheel) (blocks := c754bounds) (fun c h => Caps73u1.sound c (sub h)) 27 754 (by decide +kernel)
def c755bounds : List (ℕ × ℕ) := [(1892,330),(1962,341),(2034,354),(2132,367),(2252,384),(2336,397),(2354,400),(2430,409),(2502,426),(2590,438),(2686,454),(2802,471),(2915,487)]
def c755tree : CapTree := (.slab .leaf .leaf)
theorem c755 : PaidIndex 27 755 := by
  have sub : c755bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps73u1.bounds)
  exact c755tree.paid (domain := p73.wheel) (blocks := c755bounds) (fun c h => Caps73u1.sound c (sub h)) 27 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(1824,319),(1890,329),(1962,341),(2034,354),(2132,367),(2246,383),(2252,384),(2268,387),(2318,393),(2390,406),(2480,419),(2562,434),(2646,449),(2750,464),(2806,472)]
def c756tree : CapTree := (.slab .leaf .leaf)
theorem c756 : PaidIndex 27 756 := by
  have sub : c756bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps73u1.bounds)
  exact c756tree.paid (domain := p73.wheel) (blocks := c756bounds) (fun c h => Caps73u1.sound c (sub h)) 27 756 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨733, c733⟩,⟨734, c734⟩,⟨735, c735⟩,⟨736, c736⟩,⟨737, c737⟩,⟨738, c738⟩,⟨739, c739⟩,⟨740, c740⟩,⟨741, c741⟩,⟨742, c742⟩,⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩,⟨755, c755⟩,⟨756, c756⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow27Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow27Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c757bounds : List (ℕ × ℕ) := [(1764,308),(1824,319),(1892,330),(1966,342),(2036,355),(2136,368),(2154,370),(2186,375),(2198,378),(2260,386),(2336,397),(2436,410),(2526,428),(2618,444),(2702,457)]
def c757tree : CapTree := (.slab .leaf .leaf)
theorem c757 : PaidIndex 27 757 := by
  have sub : c757bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps73u1.bounds)
  exact c757tree.paid (domain := p73.wheel) (blocks := c757bounds) (fun c h => Caps73u1.sound c (sub h)) 27 757 (by decide +kernel)
def c758bounds : List (ℕ × ℕ) := [(1700,298),(1764,308),(1824,319),(1892,330),(1970,343),(2060,357),(2100,362),(2107,364),(2148,369),(2198,378),(2274,387),(2360,400),(2456,415),(2552,432),(2601,441)]
def c758tree : CapTree := (.slab .leaf .leaf)
theorem c758 : PaidIndex 27 758 := by
  have sub : c758bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps73u1.bounds)
  exact c758tree.paid (domain := p73.wheel) (blocks := c758bounds) (fun c h => Caps73u1.sound c (sub h)) 27 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(1650,289),(1722,300),(1784,313),(1866,325),(1956,339),(1992,346),(2020,352),(2031,354),(2060,357),(2116,364),(2178,374),(2256,385),(2352,399),(2462,416),(2504,427)]
def c759tree : CapTree := (.slab .leaf .leaf)
theorem c759 : PaidIndex 27 759 := by
  have sub : c759bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps73u1.bounds)
  exact c759tree.paid (domain := p73.wheel) (blocks := c759bounds) (fun c h => Caps73u1.sound c (sub h)) 27 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(1572,279),(1630,287),(1696,297),(1770,309),(1850,323),(1922,334),(1940,337),(1957,340),(1962,341),(2000,348),(2034,354),(2076,360),(2136,368),(2198,378),(2288,389),(2386,405),(2411,409)]
def c760tree : CapTree := (.slab .leaf .leaf)
theorem c760 : PaidIndex 27 760 := by
  have sub : c760bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps73u1.bounds)
  exact c760tree.paid (domain := p73.wheel) (blocks := c760bounds) (fun c h => Caps73u1.sound c (sub h)) 27 760 (by decide +kernel)
def c761bounds : List (ℕ × ℕ) := [(1512,264),(1535,267),(1546,274),(1562,276),(1568,278),(1580,280),(1590,282),(1602,283),(1622,286),(1650,289),(1682,294),(1722,300),(1760,307),(1802,314),(1830,321),(1872,326),(1922,334),(1970,343),(2016,351),(2076,360),(2154,370),(2252,384),(2321,394)]
def c761tree : CapTree := .leaf
theorem c761 : PaidIndex 27 761 := by
  have sub : c761bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps73u1.bounds)
  exact c761tree.paid (domain := p73.wheel) (blocks := c761bounds) (fun c h => Caps73u1.sound c (sub h)) 27 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(1488,259),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1772,310),(1812,316),(1854,324),(1896,331),(1956,339),(2004,349),(2064,358),(2148,369),(2235,382)]
def c762tree : CapTree := .leaf
theorem c762 : PaidIndex 27 762 := by
  have sub : c762bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps73u1.bounds)
  exact c762tree.paid (domain := p73.wheel) (blocks := c762bounds) (fun c h => Caps73u1.sound c (sub h)) 27 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(1460,255),(1496,261),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2050,356),(2126,366),(2193,377)]
def c763tree : CapTree := .leaf
theorem c763 : PaidIndex 27 763 := by
  have sub : c763bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps73u1.bounds)
  exact c763tree.paid (domain := p73.wheel) (blocks := c763bounds) (fun c h => Caps73u1.sound c (sub h)) 27 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1566,277),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2151,370)]
def c764tree : CapTree := .leaf
theorem c764 : PaidIndex 27 764 := by
  have sub : c764bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps73u1.bounds)
  exact c764tree.paid (domain := p73.wheel) (blocks := c764bounds) (fun c h => Caps73u1.sound c (sub h)) 27 764 (by decide +kernel)
def c765bounds : List (ℕ × ℕ) := [(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2064,358),(2071,359)]
def c765tree : CapTree := .leaf
theorem c765 : PaidIndex 27 765 := by
  have sub : c765bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps73u1.bounds)
  exact c765tree.paid (domain := p73.wheel) (blocks := c765bounds) (fun c h => Caps73u1.sound c (sub h)) 27 765 (by decide +kernel)
def c766bounds : List (ℕ × ℕ) := [(1320,230),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347)]
def c766tree : CapTree := .leaf
theorem c766 : PaidIndex 27 766 := by
  have sub : c766bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps73u1.bounds)
  exact c766tree.paid (domain := p73.wheel) (blocks := c766bounds) (fun c h => Caps73u1.sound c (sub h)) 27 766 (by decide +kernel)
def c767bounds : List (ℕ × ℕ) := [(1266,222),(1302,227),(1344,234),(1376,241),(1412,247),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1650,289),(1692,296),(1742,304),(1784,313),(1830,321),(1890,329),(1920,334)]
def c767tree : CapTree := .leaf
theorem c767 : PaidIndex 27 767 := by
  have sub : c767bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps73u1.bounds)
  exact c767tree.paid (domain := p73.wheel) (blocks := c767bounds) (fun c h => Caps73u1.sound c (sub h)) 27 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(1218,214),(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1696,297),(1750,305),(1806,315),(1848,323)]
def c768tree : CapTree := .leaf
theorem c768 : PaidIndex 27 768 := by
  have sub : c768bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps73u1.bounds)
  exact c768tree.paid (domain := p73.wheel) (blocks := c768bounds) (fun c h => Caps73u1.sound c (sub h)) 27 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(1180,207),(1202,212),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1488,259),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1756,306),(1779,312)]
def c769tree : CapTree := .leaf
theorem c769 : PaidIndex 27 769 := by
  have sub : c769bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps73u1.bounds)
  exact c769tree.paid (domain := p73.wheel) (blocks := c769bounds) (fun c h => Caps73u1.sound c (sub h)) 27 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1652,290),(1706,299),(1713,300)]
def c770tree : CapTree := .leaf
theorem c770 : PaidIndex 27 770 := by
  have sub : c770bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps73u1.bounds)
  exact c770tree.paid (domain := p73.wheel) (blocks := c770bounds) (fun c h => Caps73u1.sound c (sub h)) 27 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(1098,194),(1122,198),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1430,249),(1488,259),(1535,267),(1568,278),(1606,284),(1649,289)]
def c771tree : CapTree := .leaf
theorem c771 : PaidIndex 27 771 := by
  have sub : c771bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps73u1.bounds)
  exact c771tree.paid (domain := p73.wheel) (blocks := c771bounds) (fun c h => Caps73u1.sound c (sub h)) 27 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(1050,187),(1070,190),(1098,194),(1124,199),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1362,237),(1412,247),(1470,256),(1530,266),(1566,277),(1588,282)]
def c772tree : CapTree := .leaf
theorem c772 : PaidIndex 27 772 := by
  have sub : c772bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps73u1.bounds)
  exact c772tree.paid (domain := p73.wheel) (blocks := c772bounds) (fun c h => Caps73u1.sound c (sub h)) 27 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1528,266)]
def c773tree : CapTree := .leaf
theorem c773 : PaidIndex 27 773 := by
  have sub : c773bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps73u1.bounds)
  exact c773tree.paid (domain := p73.wheel) (blocks := c773bounds) (fun c h => Caps73u1.sound c (sub h)) 27 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(980,175),(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1278,224),(1332,232),(1386,242),(1448,252),(1472,257)]
def c774tree : CapTree := .leaf
theorem c774 : PaidIndex 27 774 := by
  have sub : c774bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps73u1.bounds)
  exact c774tree.paid (domain := p73.wheel) (blocks := c774bounds) (fun c h => Caps73u1.sound c (sub h)) 27 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(942,169),(966,172),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1232,217),(1284,225),(1344,234),(1404,245),(1417,248)]
def c775tree : CapTree := .leaf
theorem c775 : PaidIndex 27 775 := by
  have sub : c775bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps73u1.bounds)
  exact c775tree.paid (domain := p73.wheel) (blocks := c775bounds) (fun c h => Caps73u1.sound c (sub h)) 27 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(902,163),(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1346,235),(1364,239)]
def c776tree : CapTree := .leaf
theorem c776 : PaidIndex 27 776 := by
  have sub : c776bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps73u1.bounds)
  exact c776tree.paid (domain := p73.wheel) (blocks := c776bounds) (fun c h => Caps73u1.sound c (sub h)) 27 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1124,199),(1172,206),(1220,215),(1278,224),(1313,229)]
def c777tree : CapTree := .leaf
theorem c777 : PaidIndex 27 777 := by
  have sub : c777bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps73u1.bounds)
  exact c777tree.paid (domain := p73.wheel) (blocks := c777bounds) (fun c h => Caps73u1.sound c (sub h)) 27 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(860,156),(872,158),(886,160),(902,163),(930,166),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1186,208),(1238,218),(1264,222)]
def c778tree : CapTree := .leaf
theorem c778 : PaidIndex 27 778 := by
  have sub : c778bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps73u1.bounds)
  exact c778tree.paid (domain := p73.wheel) (blocks := c778bounds) (fun c h => Caps73u1.sound c (sub h)) 27 778 (by decide +kernel)
def c779bounds : List (ℕ × ℕ) := [(842,153),(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1186,208),(1238,218),(1240,219)]
def c779tree : CapTree := .leaf
theorem c779 : PaidIndex 27 779 := by
  have sub : c779bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps73u1.bounds)
  exact c779tree.paid (domain := p73.wheel) (blocks := c779bounds) (fun c h => Caps73u1.sound c (sub h)) 27 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1217,214)]
def c780tree : CapTree := .leaf
theorem c780 : PaidIndex 27 780 := by
  have sub : c780bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps73u1.bounds)
  exact c780tree.paid (domain := p73.wheel) (blocks := c780bounds) (fun c h => Caps73u1.sound c (sub h)) 27 780 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨757, c757⟩,⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩,⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩,⟨765, c765⟩,⟨766, c766⟩,⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩,⟨779, c779⟩,⟨780, c780⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow27Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow27Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c781bounds : List (ℕ × ℕ) := [(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1172,206)]
def c781tree : CapTree := .leaf
theorem c781 : PaidIndex 27 781 := by
  have sub : c781bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps73u1.bounds)
  exact c781tree.paid (domain := p73.wheel) (blocks := c781bounds) (fun c h => Caps73u1.sound c (sub h)) 27 781 (by decide +kernel)
def c782bounds : List (ℕ × ℕ) := [(762,139),(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1128,200)]
def c782tree : CapTree := .leaf
theorem c782 : PaidIndex 27 782 := by
  have sub : c782bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps73u1.bounds)
  exact c782tree.paid (domain := p73.wheel) (blocks := c782bounds) (fun c h => Caps73u1.sound c (sub h)) 27 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1086,193)]
def c783tree : CapTree := .leaf
theorem c783 : PaidIndex 27 783 := by
  have sub : c783bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps73u1.bounds)
  exact c783tree.paid (domain := p73.wheel) (blocks := c783bounds) (fun c h => Caps73u1.sound c (sub h)) 27 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1046,186)]
def c784tree : CapTree := .leaf
theorem c784 : PaidIndex 27 784 := by
  have sub : c784bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps73u1.bounds)
  exact c784tree.paid (domain := p73.wheel) (blocks := c784bounds) (fun c h => Caps73u1.sound c (sub h)) 27 784 (by decide +kernel)
def c785bounds : List (ℕ × ℕ) := [(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(936,168),(976,174),(1007,179)]
def c785tree : CapTree := .leaf
theorem c785 : PaidIndex 27 785 := by
  have sub : c785bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps73u1.bounds)
  exact c785tree.paid (domain := p73.wheel) (blocks := c785bounds) (fun c h => Caps73u1.sound c (sub h)) 27 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(969,174)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 27 786 := by
  have sub : c786bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps73u1.bounds)
  exact c786tree.paid (domain := p73.wheel) (blocks := c786bounds) (fun c h => Caps73u1.sound c (sub h)) 27 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(634,117),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(933,168)]
def c787tree : CapTree := .leaf
theorem c787 : PaidIndex 27 787 := by
  have sub : c787bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps73u1.bounds)
  exact c787tree.paid (domain := p73.wheel) (blocks := c787bounds) (fun c h => Caps73u1.sound c (sub h)) 27 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(744,136),(762,139),(788,143),(812,148),(838,152),(866,157),(898,162)]
def c788tree : CapTree := .leaf
theorem c788 : PaidIndex 27 788 := by
  have sub : c788bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps73u1.bounds)
  exact c788tree.paid (domain := p73.wheel) (blocks := c788bounds) (fun c h => Caps73u1.sound c (sub h)) 27 788 (by decide +kernel)
def c789bounds : List (ℕ × ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(865,157)]
def c789tree : CapTree := .leaf
theorem c789 : PaidIndex 27 789 := by
  have sub : c789bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps73u1.bounds)
  exact c789tree.paid (domain := p73.wheel) (blocks := c789bounds) (fun c h => Caps73u1.sound c (sub h)) 27 789 (by decide +kernel)
def c790bounds : List (ℕ × ℕ) := [(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(818,150),(833,152)]
def c790tree : CapTree := .leaf
theorem c790 : PaidIndex 27 790 := by
  have sub : c790bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps73u1.bounds)
  exact c790tree.paid (domain := p73.wheel) (blocks := c790bounds) (fun c h => Caps73u1.sound c (sub h)) 27 790 (by decide +kernel)
def c791bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(802,146)]
def c791tree : CapTree := .leaf
theorem c791 : PaidIndex 27 791 := by
  have sub : c791bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps73u1.bounds)
  exact c791tree.paid (domain := p73.wheel) (blocks := c791bounds) (fun c h => Caps73u1.sound c (sub h)) 27 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(772,142)]
def c792tree : CapTree := .leaf
theorem c792 : PaidIndex 27 792 := by
  have sub : c792bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps73u1.bounds)
  exact c792tree.paid (domain := p73.wheel) (blocks := c792bounds) (fun c h => Caps73u1.sound c (sub h)) 27 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(743,136)]
def c793tree : CapTree := .leaf
theorem c793 : PaidIndex 27 793 := by
  have sub : c793bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps73u1.bounds)
  exact c793tree.paid (domain := p73.wheel) (blocks := c793bounds) (fun c h => Caps73u1.sound c (sub h)) 27 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(715,132)]
def c794tree : CapTree := .leaf
theorem c794 : PaidIndex 27 794 := by
  have sub : c794bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps73u1.bounds)
  exact c794tree.paid (domain := p73.wheel) (blocks := c794bounds) (fun c h => Caps73u1.sound c (sub h)) 27 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(702,129)]
def c795tree : CapTree := .leaf
theorem c795 : PaidIndex 27 795 := by
  have sub : c795bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps73u1.bounds)
  exact c795tree.paid (domain := p73.wheel) (blocks := c795bounds) (fun c h => Caps73u1.sound c (sub h)) 27 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(686,127),(689,128)]
def c796tree : CapTree := .leaf
theorem c796 : PaidIndex 27 796 := by
  have sub : c796bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps73u1.bounds)
  exact c796tree.paid (domain := p73.wheel) (blocks := c796bounds) (fun c h => Caps73u1.sound c (sub h)) 27 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(586,109),(608,113),(642,118),(663,124)]
def c797tree : CapTree := .leaf
theorem c797 : PaidIndex 27 797 := by
  have sub : c797bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps73u1.bounds)
  exact c797tree.paid (domain := p73.wheel) (blocks := c797bounds) (fun c h => Caps73u1.sound c (sub h)) 27 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(638,118)]
def c798tree : CapTree := .leaf
theorem c798 : PaidIndex 27 798 := by
  have sub : c798bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps73u1.bounds)
  exact c798tree.paid (domain := p73.wheel) (blocks := c798bounds) (fun c h => Caps73u1.sound c (sub h)) 27 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(615,115)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 27 799 := by
  have sub : c799bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps73u1.bounds)
  exact c799tree.paid (domain := p73.wheel) (blocks := c799bounds) (fun c h => Caps73u1.sound c (sub h)) 27 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(592,110)]
def c800tree : CapTree := .leaf
theorem c800 : PaidIndex 27 800 := by
  have sub : c800bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps73u1.bounds)
  exact c800tree.paid (domain := p73.wheel) (blocks := c800bounds) (fun c h => Caps73u1.sound c (sub h)) 27 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(570,108)]
def c801tree : CapTree := .leaf
theorem c801 : PaidIndex 27 801 := by
  have sub : c801bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps73u1.bounds)
  exact c801tree.paid (domain := p73.wheel) (blocks := c801bounds) (fun c h => Caps73u1.sound c (sub h)) 27 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(548,103)]
def c802tree : CapTree := .leaf
theorem c802 : PaidIndex 27 802 := by
  have sub : c802bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps73u1.bounds)
  exact c802tree.paid (domain := p73.wheel) (blocks := c802bounds) (fun c h => Caps73u1.sound c (sub h)) 27 802 (by decide +kernel)
def c803bounds : List (ℕ × ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(528,100)]
def c803tree : CapTree := .leaf
theorem c803 : PaidIndex 27 803 := by
  have sub : c803bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps73u1.bounds)
  exact c803tree.paid (domain := p73.wheel) (blocks := c803bounds) (fun c h => Caps73u1.sound c (sub h)) 27 803 (by decide +kernel)
def c804bounds : List (ℕ × ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(508,96)]
def c804tree : CapTree := .leaf
theorem c804 : PaidIndex 27 804 := by
  have sub : c804bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c804bounds.Sublist Caps73u1.bounds)
  exact c804tree.paid (domain := p73.wheel) (blocks := c804bounds) (fun c h => Caps73u1.sound c (sub h)) 27 804 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨781, c781⟩,⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩,⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩,⟨789, c789⟩,⟨790, c790⟩,⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩,⟨803, c803⟩,⟨804, c804⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow27Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow27Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c805bounds : List (ℕ × ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(489,93)]
def c805tree : CapTree := .leaf
theorem c805 : PaidIndex 27 805 := by
  have sub : c805bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c805bounds.Sublist Caps73u1.bounds)
  exact c805tree.paid (domain := p73.wheel) (blocks := c805bounds) (fun c h => Caps73u1.sound c (sub h)) 27 805 (by decide +kernel)
def c806bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(410,78),(422,80),(438,83),(450,86),(462,88),(471,90)]
def c806tree : CapTree := .leaf
theorem c806 : PaidIndex 27 806 := by
  have sub : c806bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c806bounds.Sublist Caps73u1.bounds)
  exact c806tree.paid (domain := p73.wheel) (blocks := c806bounds) (fun c h => Caps73u1.sound c (sub h)) 27 806 (by decide +kernel)
def c807bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(390,74),(398,77),(410,78),(426,81),(440,84),(452,87),(454,88)]
def c807tree : CapTree := .leaf
theorem c807 : PaidIndex 27 807 := by
  have sub : c807bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c807bounds.Sublist Caps73u1.bounds)
  exact c807tree.paid (domain := p73.wheel) (blocks := c807bounds) (fun c h => Caps73u1.sound c (sub h)) 27 807 (by decide +kernel)
def c808bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(410,78),(432,82),(437,83)]
def c808tree : CapTree := .leaf
theorem c808 : PaidIndex 27 808 := by
  have sub : c808bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c808bounds.Sublist Caps73u1.bounds)
  exact c808tree.paid (domain := p73.wheel) (blocks := c808bounds) (fun c h => Caps73u1.sound c (sub h)) 27 808 (by decide +kernel)
def c809bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(420,79)]
def c809tree : CapTree := .leaf
theorem c809 : PaidIndex 27 809 := by
  have sub : c809bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c809bounds.Sublist Caps73u1.bounds)
  exact c809tree.paid (domain := p73.wheel) (blocks := c809bounds) (fun c h => Caps73u1.sound c (sub h)) 27 809 (by decide +kernel)
def c810bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(405,78)]
def c810tree : CapTree := .leaf
theorem c810 : PaidIndex 27 810 := by
  have sub : c810bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c810bounds.Sublist Caps73u1.bounds)
  exact c810tree.paid (domain := p73.wheel) (blocks := c810bounds) (fun c h => Caps73u1.sound c (sub h)) 27 810 (by decide +kernel)
def c811bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(362,69),(378,72),(396,76),(397,77)]
def c811tree : CapTree := .leaf
theorem c811 : PaidIndex 27 811 := by
  have sub : c811bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c811bounds.Sublist Caps73u1.bounds)
  exact c811tree.paid (domain := p73.wheel) (blocks := c811bounds) (fun c h => Caps73u1.sound c (sub h)) 27 811 (by decide +kernel)
def c812bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70),(390,74)]
def c812tree : CapTree := .leaf
theorem c812 : PaidIndex 27 812 := by
  have sub : c812bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c812bounds.Sublist Caps73u1.bounds)
  exact c812tree.paid (domain := p73.wheel) (blocks := c812bounds) (fun c h => Caps73u1.sound c (sub h)) 27 812 (by decide +kernel)
def c813bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(375,72)]
def c813tree : CapTree := .leaf
theorem c813 : PaidIndex 27 813 := by
  have sub : c813bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c813bounds.Sublist Caps73u1.bounds)
  exact c813tree.paid (domain := p73.wheel) (blocks := c813bounds) (fun c h => Caps73u1.sound c (sub h)) 27 813 (by decide +kernel)
def c814bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(361,69)]
def c814tree : CapTree := .leaf
theorem c814 : PaidIndex 27 814 := by
  have sub : c814bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c814bounds.Sublist Caps73u1.bounds)
  exact c814tree.paid (domain := p73.wheel) (blocks := c814bounds) (fun c h => Caps73u1.sound c (sub h)) 27 814 (by decide +kernel)
def c815bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(348,67)]
def c815tree : CapTree := .leaf
theorem c815 : PaidIndex 27 815 := by
  have sub : c815bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c815bounds.Sublist Caps73u1.bounds)
  exact c815tree.paid (domain := p73.wheel) (blocks := c815bounds) (fun c h => Caps73u1.sound c (sub h)) 27 815 (by decide +kernel)
def c816bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(335,65)]
def c816tree : CapTree := .leaf
theorem c816 : PaidIndex 27 816 := by
  have sub : c816bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c816bounds.Sublist Caps73u1.bounds)
  exact c816tree.paid (domain := p73.wheel) (blocks := c816bounds) (fun c h => Caps73u1.sound c (sub h)) 27 816 (by decide +kernel)
def c817bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(310,61),(322,63)]
def c817tree : CapTree := .leaf
theorem c817 : PaidIndex 27 817 := by
  have sub : c817bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c817bounds.Sublist Caps73u1.bounds)
  exact c817tree.paid (domain := p73.wheel) (blocks := c817bounds) (fun c h => Caps73u1.sound c (sub h)) 27 817 (by decide +kernel)
def c818bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(260,52),(272,55),(288,57),(310,61)]
def c818tree : CapTree := .leaf
theorem c818 : PaidIndex 27 818 := by
  have sub : c818bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c818bounds.Sublist Caps73u1.bounds)
  exact c818tree.paid (domain := p73.wheel) (blocks := c818bounds) (fun c h => Caps73u1.sound c (sub h)) 27 818 (by decide +kernel)
def c819bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(278,56),(299,59)]
def c819tree : CapTree := .leaf
theorem c819 : PaidIndex 27 819 := by
  have sub : c819bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c819bounds.Sublist Caps73u1.bounds)
  exact c819tree.paid (domain := p73.wheel) (blocks := c819bounds) (fun c h => Caps73u1.sound c (sub h)) 27 819 (by decide +kernel)
def c820bounds : List (ℕ × ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(288,57)]
def c820tree : CapTree := .leaf
theorem c820 : PaidIndex 27 820 := by
  have sub : c820bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c820bounds.Sublist Caps73u1.bounds)
  exact c820tree.paid (domain := p73.wheel) (blocks := c820bounds) (fun c h => Caps73u1.sound c (sub h)) 27 820 (by decide +kernel)
def c821bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(277,56)]
def c821tree : CapTree := .leaf
theorem c821 : PaidIndex 27 821 := by
  have sub : c821bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c821bounds.Sublist Caps73u1.bounds)
  exact c821tree.paid (domain := p73.wheel) (blocks := c821bounds) (fun c h => Caps73u1.sound c (sub h)) 27 821 (by decide +kernel)
def c822bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(267,54)]
def c822tree : CapTree := .leaf
theorem c822 : PaidIndex 27 822 := by
  have sub : c822bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c822bounds.Sublist Caps73u1.bounds)
  exact c822tree.paid (domain := p73.wheel) (blocks := c822bounds) (fun c h => Caps73u1.sound c (sub h)) 27 822 (by decide +kernel)
def c823bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(257,52)]
def c823tree : CapTree := .leaf
theorem c823 : PaidIndex 27 823 := by
  have sub : c823bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c823bounds.Sublist Caps73u1.bounds)
  exact c823tree.paid (domain := p73.wheel) (blocks := c823bounds) (fun c h => Caps73u1.sound c (sub h)) 27 823 (by decide +kernel)
def c824bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(247,51)]
def c824tree : CapTree := .leaf
theorem c824 : PaidIndex 27 824 := by
  have sub : c824bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c824bounds.Sublist Caps73u1.bounds)
  exact c824tree.paid (domain := p73.wheel) (blocks := c824bounds) (fun c h => Caps73u1.sound c (sub h)) 27 824 (by decide +kernel)
def c825bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(238,48)]
def c825tree : CapTree := .leaf
theorem c825 : PaidIndex 27 825 := by
  have sub : c825bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c825bounds.Sublist Caps73u1.bounds)
  exact c825tree.paid (domain := p73.wheel) (blocks := c825bounds) (fun c h => Caps73u1.sound c (sub h)) 27 825 (by decide +kernel)
def c826bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(229,47)]
def c826tree : CapTree := .leaf
theorem c826 : PaidIndex 27 826 := by
  have sub : c826bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c826bounds.Sublist Caps73u1.bounds)
  exact c826tree.paid (domain := p73.wheel) (blocks := c826bounds) (fun c h => Caps73u1.sound c (sub h)) 27 826 (by decide +kernel)
def c827bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(225,47)]
def c827tree : CapTree := .leaf
theorem c827 : PaidIndex 27 827 := by
  have sub : c827bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c827bounds.Sublist Caps73u1.bounds)
  exact c827tree.paid (domain := p73.wheel) (blocks := c827bounds) (fun c h => Caps73u1.sound c (sub h)) 27 827 (by decide +kernel)
def c828bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(218,46),(221,47)]
def c828tree : CapTree := .leaf
theorem c828 : PaidIndex 27 828 := by
  have sub : c828bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c828bounds.Sublist Caps73u1.bounds)
  exact c828tree.paid (domain := p73.wheel) (blocks := c828bounds) (fun c h => Caps73u1.sound c (sub h)) 27 828 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨805, c805⟩,⟨806, c806⟩,⟨807, c807⟩,⟨808, c808⟩,⟨809, c809⟩,⟨810, c810⟩,⟨811, c811⟩,⟨812, c812⟩,⟨813, c813⟩,⟨814, c814⟩,⟨815, c815⟩,⟨816, c816⟩,⟨817, c817⟩,⟨818, c818⟩,⟨819, c819⟩,⟨820, c820⟩,⟨821, c821⟩,⟨822, c822⟩,⟨823, c823⟩,⟨824, c824⟩,⟨825, c825⟩,⟨826, c826⟩,⟨827, c827⟩,⟨828, c828⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow27Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow27Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c829bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(212,44)]
def c829tree : CapTree := .leaf
theorem c829 : PaidIndex 27 829 := by
  have sub : c829bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c829bounds.Sublist Caps73u1.bounds)
  exact c829tree.paid (domain := p73.wheel) (blocks := c829bounds) (fun c h => Caps73u1.sound c (sub h)) 27 829 (by decide +kernel)
def c830bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(205,43)]
def c830tree : CapTree := .leaf
theorem c830 : PaidIndex 27 830 := by
  have sub : c830bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c830bounds.Sublist Caps73u1.bounds)
  exact c830tree.paid (domain := p73.wheel) (blocks := c830bounds) (fun c h => Caps73u1.sound c (sub h)) 27 830 (by decide +kernel)
def c831bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(197,42)]
def c831tree : CapTree := .leaf
theorem c831 : PaidIndex 27 831 := by
  have sub : c831bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c831bounds.Sublist Caps73u1.bounds)
  exact c831tree.paid (domain := p73.wheel) (blocks := c831bounds) (fun c h => Caps73u1.sound c (sub h)) 27 831 (by decide +kernel)
def c832bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(190,41)]
def c832tree : CapTree := .leaf
theorem c832 : PaidIndex 27 832 := by
  have sub : c832bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c832bounds.Sublist Caps73u1.bounds)
  exact c832tree.paid (domain := p73.wheel) (blocks := c832bounds) (fun c h => Caps73u1.sound c (sub h)) 27 832 (by decide +kernel)
def c833bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(183,39)]
def c833tree : CapTree := .leaf
theorem c833 : PaidIndex 27 833 := by
  have sub : c833bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c833bounds.Sublist Caps73u1.bounds)
  exact c833tree.paid (domain := p73.wheel) (blocks := c833bounds) (fun c h => Caps73u1.sound c (sub h)) 27 833 (by decide +kernel)
def c834bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37)]
def c834tree : CapTree := .leaf
theorem c834 : PaidIndex 27 834 := by
  have sub : c834bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c834bounds.Sublist Caps73u1.bounds)
  exact c834tree.paid (domain := p73.wheel) (blocks := c834bounds) (fun c h => Caps73u1.sound c (sub h)) 27 834 (by decide +kernel)
def c835bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(169,37)]
def c835tree : CapTree := .leaf
theorem c835 : PaidIndex 27 835 := by
  have sub : c835bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c835bounds.Sublist Caps73u1.bounds)
  exact c835tree.paid (domain := p73.wheel) (blocks := c835bounds) (fun c h => Caps73u1.sound c (sub h)) 27 835 (by decide +kernel)
def c836bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(158,34),(162,35),(163,36)]
def c836tree : CapTree := .leaf
theorem c836 : PaidIndex 27 836 := by
  have sub : c836bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c836bounds.Sublist Caps73u1.bounds)
  exact c836tree.paid (domain := p73.wheel) (blocks := c836bounds) (fun c h => Caps73u1.sound c (sub h)) 27 836 (by decide +kernel)
def c837bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(157,34)]
def c837tree : CapTree := .leaf
theorem c837 : PaidIndex 27 837 := by
  have sub : c837bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c837bounds.Sublist Caps73u1.bounds)
  exact c837tree.paid (domain := p73.wheel) (blocks := c837bounds) (fun c h => Caps73u1.sound c (sub h)) 27 837 (by decide +kernel)
def c838bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(151,32)]
def c838tree : CapTree := .leaf
theorem c838 : PaidIndex 27 838 := by
  have sub : c838bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c838bounds.Sublist Caps73u1.bounds)
  exact c838tree.paid (domain := p73.wheel) (blocks := c838bounds) (fun c h => Caps73u1.sound c (sub h)) 27 838 (by decide +kernel)
def c839bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(145,31)]
def c839tree : CapTree := .leaf
theorem c839 : PaidIndex 27 839 := by
  have sub : c839bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c839bounds.Sublist Caps73u1.bounds)
  exact c839tree.paid (domain := p73.wheel) (blocks := c839bounds) (fun c h => Caps73u1.sound c (sub h)) 27 839 (by decide +kernel)
def c840bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(140,30)]
def c840tree : CapTree := .leaf
theorem c840 : PaidIndex 27 840 := by
  have sub : c840bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c840bounds.Sublist Caps73u1.bounds)
  exact c840tree.paid (domain := p73.wheel) (blocks := c840bounds) (fun c h => Caps73u1.sound c (sub h)) 27 840 (by decide +kernel)
def c841bounds : List (ℕ × ℕ) := [(110,24),(120,26),(130,28),(135,29)]
def c841tree : CapTree := .leaf
theorem c841 : PaidIndex 27 841 := by
  have sub : c841bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c841bounds.Sublist Caps73u1.bounds)
  exact c841tree.paid (domain := p73.wheel) (blocks := c841bounds) (fun c h => Caps73u1.sound c (sub h)) 27 841 (by decide +kernel)
def c842bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28)]
def c842tree : CapTree := .leaf
theorem c842 : PaidIndex 27 842 := by
  have sub : c842bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c842bounds.Sublist Caps73u1.bounds)
  exact c842tree.paid (domain := p73.wheel) (blocks := c842bounds) (fun c h => Caps73u1.sound c (sub h)) 27 842 (by decide +kernel)
def c843bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(127,28)]
def c843tree : CapTree := .leaf
theorem c843 : PaidIndex 27 843 := by
  have sub : c843bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c843bounds.Sublist Caps73u1.bounds)
  exact c843tree.paid (domain := p73.wheel) (blocks := c843bounds) (fun c h => Caps73u1.sound c (sub h)) 27 843 (by decide +kernel)
def c844bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(125,27)]
def c844tree : CapTree := .leaf
theorem c844 : PaidIndex 27 844 := by
  have sub : c844bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c844bounds.Sublist Caps73u1.bounds)
  exact c844tree.paid (domain := p73.wheel) (blocks := c844bounds) (fun c h => Caps73u1.sound c (sub h)) 27 844 (by decide +kernel)
def c845bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26)]
def c845tree : CapTree := .leaf
theorem c845 : PaidIndex 27 845 := by
  have sub : c845bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c845bounds.Sublist Caps73u1.bounds)
  exact c845tree.paid (domain := p73.wheel) (blocks := c845bounds) (fun c h => Caps73u1.sound c (sub h)) 27 845 (by decide +kernel)
def c846bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(116,26)]
def c846tree : CapTree := .leaf
theorem c846 : PaidIndex 27 846 := by
  have sub : c846bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c846bounds.Sublist Caps73u1.bounds)
  exact c846tree.paid (domain := p73.wheel) (blocks := c846bounds) (fun c h => Caps73u1.sound c (sub h)) 27 846 (by decide +kernel)
def c847bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(112,25)]
def c847tree : CapTree := .leaf
theorem c847 : PaidIndex 27 847 := by
  have sub : c847bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c847bounds.Sublist Caps73u1.bounds)
  exact c847tree.paid (domain := p73.wheel) (blocks := c847bounds) (fun c h => Caps73u1.sound c (sub h)) 27 847 (by decide +kernel)
def c918bounds : List (ℕ × ℕ) := [(8,3),(9,4)]
def c918tree : CapTree := (.slab (.slab (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)))) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))))
theorem c918 : PaidIndex 27 918 := by
  have sub : c918bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c918bounds.Sublist Caps73u1.bounds)
  exact c918tree.paid (domain := p73.wheel) (blocks := c918bounds) (fun c h => Caps73u1.sound c (sub h)) 27 918 (by decide +kernel)
def c919bounds : List (ℕ × ℕ) := [(8,3),(9,4)]
def c919tree : CapTree := (.slab .leaf (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)) (.slab .leaf (.cut .leaf .leaf)))) .leaf) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)))) .leaf) (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf (.slab .leaf .leaf))) (.slab (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))))))
theorem c919 : PaidIndex 27 919 := by
  have sub : c919bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c919bounds.Sublist Caps73u1.bounds)
  exact c919tree.paid (domain := p73.wheel) (blocks := c919bounds) (fun c h => Caps73u1.sound c (sub h)) 27 919 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 27 j } := [⟨829, c829⟩,⟨830, c830⟩,⟨831, c831⟩,⟨832, c832⟩,⟨833, c833⟩,⟨834, c834⟩,⟨835, c835⟩,⟨836, c836⟩,⟨837, c837⟩,⟨838, c838⟩,⟨839, c839⟩,⟨840, c840⟩,⟨841, c841⟩,⟨842, c842⟩,⟨843, c843⟩,⟨844, c844⟩,⟨845, c845⟩,⟨846, c846⟩,⟨847, c847⟩,⟨918, c918⟩,⟨919, c919⟩]
def batch : PaidBatch 27 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 21 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow27Part06

namespace LegendreP2.Proofs.H25.Wheel27
def batch : PaidBatch 27 := LayerRow27.batch |>.merge WheelTables.WheelRow27Part00.batch |>.merge WheelTables.WheelRow27Part01.batch |>.merge WheelTables.WheelRow27Part02.batch |>.merge WheelTables.WheelRow27Part03.batch |>.merge WheelTables.WheelRow27Part04.batch |>.merge WheelTables.WheelRow27Part05.batch |>.merge WheelTables.WheelRow27Part06.batch
def slots : List ℕ := [684, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 918, 919, 920, 927, 928]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 27 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 168 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel27
