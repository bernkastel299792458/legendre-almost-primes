import AllLayers
import Caps67u1
import Caps67u10
import Caps67u4
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c662bounds : List (ℕ × ℕ) := [(18570,2759),(18820,2797),(19150,2836),(19530,2886),(19920,2942),(20340,3002),(20820,3063),(21370,3138),(21970,3219),(22660,3310),(23430,3415),(24280,3531),(24890,3611),(25050,3638),(25200,3657),(25230,3660),(25430,3688),(25600,3712),(25670,3717),(25920,3751),(26190,3788),(26530,3828),(26880,3878),(27230,3929),(27620,3980),(28020,4035),(28480,4095),(28960,4162),(29520,4233),(30160,4315),(30870,4407),(31640,4512),(32500,4624),(33410,4749),(34470,4881),(34600,4896)]
def c662tree : CapTree := (.slab .leaf .leaf)
theorem c662 : PaidIndex 26 662 := by
  have sub : c662bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c662bounds.Sublist Caps67u10.bounds)
  exact c662tree.paid (domain := p67.wheel) (blocks := c662bounds) (fun c h => Caps67u10.sound c (sub h)) 26 662 (by decide +kernel)
def c663bounds : List (ℕ × ℕ) := [(17890,2668),(18110,2698),(18360,2730),(18650,2768),(18970,2812),(19300,2861),(19690,2911),(20100,2968),(20550,3029),(21120,3098),(21690,3183),(22350,3271),(23100,3371),(23900,3483),(24000,3492),(24150,3510),(24280,3531),(24440,3550),(24630,3575),(24730,3591),(24850,3602),(25030,3634),(25230,3660),(25440,3689),(25690,3721),(25950,3757),(26280,3794),(26670,3844),(27060,3900),(27450,3958),(27860,4015),(28350,4074),(28840,4147),(29390,4218),(30040,4299),(30780,4394),(31550,4501),(32400,4615),(33330,4739),(33390,4746)]
def c663tree : CapTree := (.slab .leaf .leaf)
theorem c663 : PaidIndex 26 663 := by
  have sub : c663bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c663bounds.Sublist Caps67u10.bounds)
  exact c663tree.paid (domain := p67.wheel) (blocks := c663bounds) (fun c h => Caps67u10.sound c (sub h)) 26 663 (by decide +kernel)
def c664bounds : List (ℕ × ℕ) := [(17310,2586),(17530,2616),(17760,2648),(18000,2684),(18270,2720),(18570,2759),(18940,2805),(19320,2862),(19780,2919),(20260,2989),(20810,3061),(21420,3145),(22080,3236),(22830,3336),(23150,3380),(23280,3393),(23410,3412),(23580,3431),(23680,3448),(23710,3455),(23860,3475),(23880,3479),(24020,3497),(24230,3521),(24440,3550),(24670,3582),(24900,3614),(25140,3649),(25410,3685),(25700,3724),(26020,3765),(26430,3813),(26840,3873),(27260,3934),(27720,3994),(28260,4062),(28820,4141),(29450,4224),(30170,4316),(30980,4422),(31850,4541),(32210,4587)]
def c664tree : CapTree := (.slab .leaf .leaf)
theorem c664 : PaidIndex 26 664 := by
  have sub : c664bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c664bounds.Sublist Caps67u10.bounds)
  exact c664tree.paid (domain := p67.wheel) (blocks := c664bounds) (fun c h => Caps67u10.sound c (sub h)) 26 664 (by decide +kernel)
def c665bounds : List (ℕ × ℕ) := [(16690,2505),(16870,2527),(17050,2553),(17270,2581),(17520,2613),(17780,2652),(18080,2692),(18410,2737),(18760,2786),(19170,2840),(19630,2902),(20160,2972),(20750,3051),(21390,3140),(22080,3236),(22350,3271),(22400,3282),(22440,3289),(22470,3293),(22500,3298),(22580,3304),(22680,3313),(22800,3329),(22860,3342),(22900,3348),(23050,3363),(23070,3367),(23180,3384),(23340,3403),(23540,3426),(23720,3457),(23900,3483),(24130,3509),(24390,3541),(24660,3578),(24920,3620),(25200,3657),(25550,3700),(25920,3751),(26350,3806),(26820,3869),(27270,3935),(27780,4004),(28380,4079),(29010,4165),(29770,4260),(30570,4370),(31080,4432)]
def c665tree : CapTree := (.slab .leaf .leaf)
theorem c665 : PaidIndex 26 665 := by
  have sub : c665bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c665bounds.Sublist Caps67u10.bounds)
  exact c665tree.paid (domain := p67.wheel) (blocks := c665bounds) (fun c h => Caps67u10.sound c (sub h)) 26 665 (by decide +kernel)
def c666bounds : List (ℕ × ℕ) := [(16170,2425),(16330,2450),(16450,2473),(16600,2492),(16800,2515),(16980,2545),(17190,2570),(17450,2605),(17730,2643),(18020,2687),(18360,2730),(18740,2782),(19170,2840),(19650,2905),(20190,2978),(20800,3059),(21480,3151),(21540,3162),(21560,3165),(21580,3169),(21600,3172),(21630,3175),(21660,3177),(21690,3183),(21710,3187),(21720,3189),(21730,3192),(21770,3194),(21800,3199),(21860,3204),(21900,3212),(21970,3219),(22020,3227),(22080,3236),(22150,3245),(22210,3255),(22280,3263),(22290,3264),(22370,3275),(22420,3287),(22470,3293),(22520,3302),(22660,3310),(22800,3329),(22910,3350),(23070,3367),(23270,3391),(23500,3420),(23700,3452),(23900,3483),(24160,3512),(24440,3550),(24730,3591),(25030,3634),(25350,3679),(25710,3725),(26110,3778),(26600,3837),(27100,3908),(27630,3982),(28250,4060),(28910,4151),(29700,4249),(29980,4292)]
def c666tree : CapTree := (.slab .leaf .leaf)
theorem c666 : PaidIndex 26 666 := by
  have sub : c666bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c666bounds.Sublist Caps67u10.bounds)
  exact c666tree.paid (domain := p67.wheel) (blocks := c666bounds) (fun c h => Caps67u10.sound c (sub h)) 26 666 (by decide +kernel)
def c667bounds : List (ℕ × ℕ) := [(15640,2352),(15810,2378),(16020,2402),(16210,2436),(16390,2461),(16600,2492),(16850,2523),(17120,2561),(17430,2600),(17770,2650),(18140,2702),(18560,2757),(19040,2822),(19590,2895),(20190,2978),(20820,3063),(20850,3070),(20880,3074),(20960,3078),(21010,3090),(21120,3098),(21220,3114),(21330,3129),(21420,3145),(21520,3158),(21600,3172),(21690,3183),(21790,3198),(21900,3212),(22020,3227),(22160,3246),(22330,3268),(22470,3293),(22680,3313),(22860,3342),(23100,3371),(23350,3406),(23630,3443),(23920,3485),(24260,3527),(24630,3575),(25020,3632),(25440,3689),(25920,3751),(26470,3822),(27070,3903),(27690,3992),(28400,4082),(28930,4156)]
def c667tree : CapTree := (.slab .leaf .leaf)
theorem c667 : PaidIndex 26 667 := by
  have sub : c667bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c667bounds.Sublist Caps67u10.bounds)
  exact c667tree.paid (domain := p67.wheel) (blocks := c667bounds) (fun c h => Caps67u10.sound c (sub h)) 26 667 (by decide +kernel)
def c668bounds : List (ℕ × ℕ) := [(15050,2274),(15130,2289),(15250,2301),(15360,2320),(15450,2335),(15620,2349),(15790,2376),(16020,2402),(16210,2436),(16410,2465),(16620,2496),(16870,2527),(17140,2566),(17460,2606),(17800,2656),(18170,2708),(18630,2764),(19140,2833),(19690,2911),(20290,2993),(20370,3006),(20750,3051),(20780,3056),(21190,3106),(21600,3172),(22060,3235),(22580,3304),(23160,3382),(23570,3429),(23820,3469),(23870,3476),(24090,3503),(24230,3521),(24630,3575),(25030,3634),(25460,3692),(25940,3755),(26500,3826),(27110,3910),(27760,4000),(27910,4021)]
def c668tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c668 : PaidIndex 26 668 := by
  have sub : c668bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c668bounds.Sublist Caps67u10.bounds)
  exact c668tree.paid (domain := p67.wheel) (blocks := c668bounds) (fun c h => Caps67u10.sound c (sub h)) 26 668 (by decide +kernel)
def c669bounds : List (ℕ × ℕ) := [(14896,2209),(15404,2275),(15972,2353),(16620,2440),(17368,2538),(18220,2653),(19200,2783),(19824,2870),(20072,2902),(20300,2937),(20832,3007),(21432,3086),(22084,3175),(22792,3272),(23604,3377),(24516,3497),(25468,3632),(26544,3772),(26928,3823)]
def c669tree : CapTree := (.slab .leaf .leaf)
theorem c669 : PaidIndex 26 669 := by
  have sub : c669bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c669bounds.Sublist Caps67u4.bounds)
  exact c669tree.paid (domain := p67.wheel) (blocks := c669bounds) (fun c h => Caps67u4.sound c (sub h)) 26 669 (by decide +kernel)
def c670bounds : List (ℕ × ℕ) := [(14408,2138),(14860,2203),(15384,2272),(15948,2352),(16616,2439),(17384,2541),(18268,2658),(19164,2776),(19264,2793),(19384,2809),(19596,2842),(20088,2906),(20612,2979),(21224,3057),(21888,3148),(22596,3246),(23408,3351),(24308,3472),(25260,3604),(25980,3703)]
def c670tree : CapTree := (.slab .leaf .leaf)
theorem c670 : PaidIndex 26 670 := by
  have sub : c670bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c670bounds.Sublist Caps67u4.bounds)
  exact c670tree.paid (domain := p67.wheel) (blocks := c670bounds) (fun c h => Caps67u4.sound c (sub h)) 26 670 (by decide +kernel)
def c671bounds : List (ℕ × ℕ) := [(13924,2071),(14368,2132),(14848,2199),(15400,2274),(16028,2358),(16732,2454),(17532,2562),(18484,2685),(18496,2686),(18724,2719),(18904,2747),(19372,2808),(19880,2877),(20408,2953),(21028,3031),(21716,3123),(22472,3225),(23280,3337),(24220,3458),(25064,3574)]
def c671tree : CapTree := (.slab .leaf .leaf)
theorem c671 : PaidIndex 26 671 := by
  have sub : c671bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c671bounds.Sublist Caps67u4.bounds)
  exact c671tree.paid (domain := p67.wheel) (blocks := c671bounds) (fun c h => Caps67u4.sound c (sub h)) 26 671 (by decide +kernel)
def c672bounds : List (ℕ × ℕ) := [(13472,2008),(13908,2069),(14396,2136),(14916,2211),(15524,2290),(16204,2384),(16968,2487),(17820,2601),(17864,2606),(18084,2633),(18228,2654),(18680,2715),(19192,2782),(19712,2858),(20292,2936),(20944,3022),(21676,3119),(22488,3229),(23384,3349),(24184,3454)]
def c672tree : CapTree := (.slab .leaf .leaf)
theorem c672 : PaidIndex 26 672 := by
  have sub : c672bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c672bounds.Sublist Caps67u4.bounds)
  exact c672tree.paid (domain := p67.wheel) (blocks := c672bounds) (fun c h => Caps67u4.sound c (sub h)) 26 672 (by decide +kernel)
def c673bounds : List (ℕ × ℕ) := [(12992,1944),(13380,1998),(13820,2057),(14324,2125),(14856,2202),(15464,2284),(16176,2378),(16968,2487),(17212,2516),(17468,2554),(17584,2567),(18000,2622),(18480,2684),(18960,2756),(19480,2828),(20084,2905),(20752,2995),(21480,3093),(22308,3204),(23232,3327),(23332,3344)]
def c673tree : CapTree := (.slab .leaf .leaf)
theorem c673 : PaidIndex 26 673 := by
  have sub : c673bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c673bounds.Sublist Caps67u4.bounds)
  exact c673tree.paid (domain := p67.wheel) (blocks := c673bounds) (fun c h => Caps67u4.sound c (sub h)) 26 673 (by decide +kernel)
def c674bounds : List (ℕ × ℕ) := [(12516,1880),(12860,1926),(13236,1979),(13680,2037),(14180,2105),(14708,2182),(15316,2263),(16020,2357),(16576,2432),(16820,2465),(16872,2473),(16876,2474),(17236,2519),(17640,2573),(18096,2633),(18588,2701),(19128,2773),(19696,2855),(20312,2940),(21032,3032),(21832,3139),(22512,3232)]
def c674tree : CapTree := (.slab .leaf .leaf)
theorem c674 : PaidIndex 26 674 := by
  have sub : c674bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c674bounds.Sublist Caps67u4.bounds)
  exact c674tree.paid (domain := p67.wheel) (blocks := c674bounds) (fun c h => Caps67u4.sound c (sub h)) 26 674 (by decide +kernel)
def c675bounds : List (ℕ × ℕ) := [(12348,1855),(12708,1906),(13116,1961),(13584,2023),(14104,2097),(14684,2177),(15332,2266),(16060,2366),(16292,2395),(16308,2397),(16620,2440),(16968,2487),(17376,2540),(17820,2601),(18336,2668),(18892,2745),(19480,2828),(20160,2916),(20924,3018),(21720,3124)]
def c675tree : CapTree := (.slab .leaf .leaf)
theorem c675 : PaidIndex 26 675 := by
  have sub : c675bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c675bounds.Sublist Caps67u4.bounds)
  exact c675tree.paid (domain := p67.wheel) (blocks := c675bounds) (fun c h => Caps67u4.sound c (sub h)) 26 675 (by decide +kernel)
def c676bounds : List (ℕ × ℕ) := [(12184,1828),(12544,1884),(12956,1940),(13424,2004),(13960,2076),(14540,2159),(15204,2248),(15944,2351),(16012,2357),(16036,2360),(16380,2405),(16764,2457),(17196,2514),(17668,2579),(18192,2650),(18808,2729),(19452,2820),(20172,2918),(20992,3026),(21332,3072)]
def c676tree : CapTree := (.slab .leaf .leaf)
theorem c676 : PaidIndex 26 676 := by
  have sub : c676bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c676bounds.Sublist Caps67u4.bounds)
  exact c676tree.paid (domain := p67.wheel) (blocks := c676bounds) (fun c h => Caps67u4.sound c (sub h)) 26 676 (by decide +kernel)
def c677bounds : List (ℕ × ℕ) := [(11724,1771),(12084,1818),(12480,1873),(12940,1935),(13440,2005),(14016,2084),(14656,2173),(15384,2272),(15468,2285),(15736,2319),(15780,2325),(16140,2373),(16528,2427),(16952,2485),(17444,2549),(18000,2622),(18632,2707),(19332,2802),(20092,2907),(20936,3021),(20952,3024)]
def c677tree : CapTree := (.slab .leaf .leaf)
theorem c677 : PaidIndex 26 677 := by
  have sub : c677bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c677bounds.Sublist Caps67u4.bounds)
  exact c677tree.paid (domain := p67.wheel) (blocks := c677bounds) (fun c h => Caps67u4.sound c (sub h)) 26 677 (by decide +kernel)
def c678bounds : List (ℕ × ℕ) := [(11328,1715),(11640,1759),(12000,1806),(12396,1862),(12852,1924),(13360,1995),(13952,2074),(14584,2166),(14908,2210),(15168,2244),(15200,2248),(15464,2284),(15796,2329),(16176,2378),(16600,2436),(17072,2500),(17620,2571),(18220,2653),(18884,2744),(19620,2844),(20216,2925)]
def c678tree : CapTree := (.slab .leaf .leaf)
theorem c678 : PaidIndex 26 678 := by
  have sub : c678bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c678bounds.Sublist Caps67u4.bounds)
  exact c678tree.paid (domain := p67.wheel) (blocks := c678bounds) (fun c h => Caps67u4.sound c (sub h)) 26 678 (by decide +kernel)
def c679bounds : List (ℕ × ℕ) := [(10968,1664),(11272,1709),(11616,1756),(12048,1810),(12500,1877),(13024,1948),(13620,2029),(14308,2122),(14440,2143),(14680,2177),(14708,2182),(15000,2223),(15336,2267),(15724,2318),(16156,2376),(16632,2442),(17196,2514),(17800,2599),(18516,2690),(19284,2798),(19504,2831)]
def c679tree : CapTree := (.slab .leaf .leaf)
theorem c679 : PaidIndex 26 679 := by
  have sub : c679bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c679bounds.Sublist Caps67u4.bounds)
  exact c679tree.paid (domain := p67.wheel) (blocks := c679bounds) (fun c h => Caps67u4.sound c (sub h)) 26 679 (by decide +kernel)
def c680bounds : List (ℕ × ℕ) := [(10628,1614),(10936,1661),(11272,1709),(11648,1761),(12096,1820),(12604,1890),(13172,1969),(13824,2058),(13956,2075),(14180,2105),(14240,2115),(14536,2158),(14860,2203),(15216,2251),(15632,2306),(16092,2369),(16616,2439),(17232,2518),(17912,2612),(18680,2715),(18820,2731)]
def c680tree : CapTree := (.slab .leaf .leaf)
theorem c680 : PaidIndex 26 680 := by
  have sub : c680bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c680bounds.Sublist Caps67u4.bounds)
  exact c680tree.paid (domain := p67.wheel) (blocks := c680bounds) (fun c h => Caps67u4.sound c (sub h)) 26 680 (by decide +kernel)
def c681bounds : List (ℕ × ℕ) := [(10252,1564),(10576,1606),(10904,1657),(11268,1708),(11688,1764),(12196,1831),(12748,1910),(13368,1997),(13476,2009),(13696,2042),(13740,2047),(14032,2088),(14368,2132),(14724,2183),(15096,2237),(15556,2294),(16052,2364),(16616,2439),(17276,2525),(18024,2625),(18156,2642)]
def c681tree : CapTree := (.slab .leaf .leaf)
theorem c681 : PaidIndex 26 681 := by
  have sub : c681bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c681bounds.Sublist Caps67u4.bounds)
  exact c681tree.paid (domain := p67.wheel) (blocks := c681bounds) (fun c h => Caps67u4.sound c (sub h)) 26 681 (by decide +kernel)
def c682bounds : List (ℕ × ℕ) := [(9944,1517),(10236,1562),(10584,1607),(10960,1662),(11372,1721),(11824,1786),(12356,1857),(12960,1941),(13012,1946),(13228,1978),(13288,1982),(13584,2023),(13908,2069),(14288,2119),(14684,2177),(15096,2237),(15584,2300),(16144,2374),(16772,2459),(17496,2555),(17516,2558)]
def c682tree : CapTree := (.slab .leaf .leaf)
theorem c682 : PaidIndex 26 682 := by
  have sub : c682bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c682bounds.Sublist Caps67u4.bounds)
  exact c682tree.paid (domain := p67.wheel) (blocks := c682bounds) (fun c h => Caps67u4.sound c (sub h)) 26 682 (by decide +kernel)
def c683bounds : List (ℕ × ℕ) := [(9568,1468),(9828,1504),(10104,1545),(10432,1588),(10800,1640),(11200,1698),(11648,1761),(12196,1831),(12516,1880),(12740,1907),(12776,1915),(12964,1942),(13216,1977),(13508,2015),(13844,2060),(14220,2111),(14596,2168),(15008,2225),(15516,2288),(16060,2366),(16676,2449),(16900,2478)]
def c683tree : CapTree := (.slab .leaf .leaf)
theorem c683 : PaidIndex 26 683 := by
  have sub : c683bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c683bounds.Sublist Caps67u4.bounds)
  exact c683tree.paid (domain := p67.wheel) (blocks := c683bounds) (fun c h => Caps67u4.sound c (sub h)) 26 683 (by decide +kernel)
def c684bounds : List (ℕ × ℕ) := [(9260,1426),(9528,1463),(9848,1505),(10188,1556),(10588,1609),(11044,1673),(11552,1745),(12120,1824),(12124,1826),(12340,1854),(12360,1858),(12620,1894),(12936,1934),(13288,1982),(13668,2036),(14080,2094),(14524,2157),(15008,2225),(15584,2300),(16228,2388),(16308,2397)]
def c684tree : CapTree := (.slab .leaf .leaf)
theorem c684 : PaidIndex 26 684 := by
  have sub : c684bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c684bounds.Sublist Caps67u4.bounds)
  exact c684tree.paid (domain := p67.wheel) (blocks := c684bounds) (fun c h => Caps67u4.sound c (sub h)) 26 684 (by decide +kernel)
def c685bounds : List (ℕ × ℕ) := [(8932,1379),(9144,1411),(9384,1444),(9692,1482),(10008,1531),(10380,1581),(10800,1640),(11260,1706),(11684,1763),(11764,1779),(11888,1790),(11920,1794),(12104,1821),(12348,1855),(12612,1892),(12912,1932),(13232,1978),(13604,2027),(14016,2084),(14468,2148),(14944,2217),(15524,2290),(15732,2319)]
def c685tree : CapTree := (.slab .leaf .leaf)
theorem c685 : PaidIndex 26 685 := by
  have sub : c685bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c685bounds.Sublist Caps67u4.bounds)
  exact c685tree.paid (domain := p67.wheel) (blocks := c685bounds) (fun c h => Caps67u4.sound c (sub h)) 26 685 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨662, c662⟩,⟨663, c663⟩,⟨664, c664⟩,⟨665, c665⟩,⟨666, c666⟩,⟨667, c667⟩,⟨668, c668⟩,⟨669, c669⟩,⟨670, c670⟩,⟨671, c671⟩,⟨672, c672⟩,⟨673, c673⟩,⟨674, c674⟩,⟨675, c675⟩,⟨676, c676⟩,⟨677, c677⟩,⟨678, c678⟩,⟨679, c679⟩,⟨680, c680⟩,⟨681, c681⟩,⟨682, c682⟩,⟨683, c683⟩,⟨684, c684⟩,⟨685, c685⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c686bounds : List (ℕ × ℕ) := [(8684,1340),(8932,1379),(9212,1418),(9528,1463),(9904,1513),(10340,1573),(10820,1642),(11300,1712),(11356,1718),(11508,1740),(11512,1741),(11728,1772),(12000,1806),(12300,1848),(12620,1894),(12992,1944),(13400,2001),(13872,2064),(14396,2136),(14944,2217),(15180,2246)]
def c686tree : CapTree := (.slab .leaf .leaf)
theorem c686 : PaidIndex 26 686 := by
  have sub : c686bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c686bounds.Sublist Caps67u4.bounds)
  exact c686tree.paid (domain := p67.wheel) (blocks := c686bounds) (fun c h => Caps67u4.sound c (sub h)) 26 686 (by decide +kernel)
def c687bounds : List (ℕ × ℕ) := [(8384,1300),(8640,1335),(8912,1376),(9216,1419),(9568,1468),(9968,1524),(10432,1588),(10928,1659),(10960,1662),(11120,1688),(11356,1718),(11604,1754),(11912,1793),(12256,1840),(12616,1893),(13028,1949),(13492,2013),(14016,2084),(14580,2165),(14644,2172)]
def c687tree : CapTree := (.slab .leaf .leaf)
theorem c687 : PaidIndex 26 687 := by
  have sub : c687bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c687bounds.Sublist Caps67u4.bounds)
  exact c687tree.paid (domain := p67.wheel) (blocks := c687bounds) (fun c h => Caps67u4.sound c (sub h)) 26 687 (by decide +kernel)
def c688bounds : List (ℕ × ℕ) := [(8080,1259),(8304,1290),(8572,1326),(8860,1368),(9160,1413),(9524,1462),(9960,1521),(10444,1590),(10576,1606),(10740,1632),(10776,1638),(11000,1669),(11240,1703),(11508,1740),(11792,1782),(12124,1826),(12500,1877),(12944,1936),(13424,2004),(13980,2079),(14128,2101)]
def c688tree : CapTree := (.slab .leaf .leaf)
theorem c688 : PaidIndex 26 688 := by
  have sub : c688bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c688bounds.Sublist Caps67u4.bounds)
  exact c688tree.paid (domain := p67.wheel) (blocks := c688bounds) (fun c h => Caps67u4.sound c (sub h)) 26 688 (by decide +kernel)
def c689bounds : List (ℕ × ℕ) := [(7832,1219),(8040,1251),(8260,1285),(8528,1320),(8828,1363),(9144,1411),(9524,1462),(9960,1521),(10168,1553),(10356,1576),(10372,1579),(10572,1605),(10780,1639),(11032,1671),(11288,1710),(11580,1750),(11924,1795),(12304,1849),(12740,1907),(13200,1975),(13632,2031)]
def c689tree : CapTree := (.slab .leaf .leaf)
theorem c689 : PaidIndex 26 689 := by
  have sub : c689bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c689bounds.Sublist Caps67u4.bounds)
  exact c689tree.paid (domain := p67.wheel) (blocks := c689bounds) (fun c h => Caps67u4.sound c (sub h)) 26 689 (by decide +kernel)
def c690bounds : List (ℕ × ℕ) := [(7580,1183),(7800,1215),(8040,1251),(8304,1290),(8620,1332),(8960,1383),(9332,1437),(9784,1497),(9848,1505),(10012,1532),(10020,1534),(10216,1558),(10440,1589),(10696,1624),(10968,1664),(11260,1706),(11584,1752),(11952,1802),(12368,1860),(12852,1924),(13152,1966)]
def c690tree : CapTree := (.slab .leaf .leaf)
theorem c690 : PaidIndex 26 690 := by
  have sub : c690bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c690bounds.Sublist Caps67u4.bounds)
  exact c690tree.paid (domain := p67.wheel) (blocks := c690bounds) (fun c h => Caps67u4.sound c (sub h)) 26 690 (by decide +kernel)
def c691bounds : List (ℕ × ℕ) := [(7412,1164),(7620,1189),(7856,1223),(8100,1261),(8392,1301),(8724,1347),(9076,1401),(9484,1457),(9676,1480),(9688,1481),(9888,1509),(10080,1540),(10308,1570),(10572,1605),(10836,1645),(11120,1688),(11440,1732),(11792,1782),(12240,1837),(12688,1904)]
def c691tree : CapTree := (.slab .leaf .leaf)
theorem c691 : PaidIndex 26 691 := by
  have sub : c691bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c691bounds.Sublist Caps67u4.bounds)
  exact c691tree.paid (domain := p67.wheel) (blocks := c691bounds) (fun c h => Caps67u4.sound c (sub h)) 26 691 (by decide +kernel)
def c692bounds : List (ℕ × ℕ) := [(7268,1145),(7460,1167),(7672,1198),(7920,1232),(8184,1272),(8488,1314),(8828,1363),(9204,1417),(9464,1455),(9508,1460),(9608,1474),(9780,1496),(9964,1523),(10152,1551),(10380,1581),(10644,1616),(10912,1658),(11204,1699),(11552,1745),(11940,1799),(12368,1860),(12464,1871)]
def c692tree : CapTree := (.slab .leaf .leaf)
theorem c692 : PaidIndex 26 692 := by
  have sub : c692bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c692bounds.Sublist Caps67u4.bounds)
  exact c692tree.paid (domain := p67.wheel) (blocks := c692bounds) (fun c h => Caps67u4.sound c (sub h)) 26 692 (by decide +kernel)
def c693bounds : List (ℕ × ℕ) := [(7076,1114),(7264,1143),(7500,1173),(7776,1211),(8072,1256),(8404,1304),(8796,1357),(9160,1413),(9240,1421),(9324,1435),(9344,1440),(9520,1461),(9744,1490),(9972,1525),(10236,1562),(10568,1604),(10900,1656),(11268,1708),(11688,1764),(12196,1831),(12244,1838)]
def c693tree : CapTree := (.slab .leaf .leaf)
theorem c693 : PaidIndex 26 693 := by
  have sub : c693bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c693bounds.Sublist Caps67u4.bounds)
  exact c693tree.paid (domain := p67.wheel) (blocks := c693bounds) (fun c h => Caps67u4.sound c (sub h)) 26 693 (by decide +kernel)
def c694bounds : List (ℕ × ℕ) := [(6844,1079),(7028,1108),(7232,1138),(7488,1171),(7776,1211),(8080,1259),(8444,1308),(8856,1367),(8860,1368),(8992,1391),(9028,1395),(9156,1412),(9332,1437),(9548,1465),(9796,1499),(10064,1538),(10376,1580),(10720,1629),(11088,1682),(11512,1741),(11812,1783)]
def c694tree : CapTree := (.slab .leaf .leaf)
theorem c694 : PaidIndex 26 694 := by
  have sub : c694bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c694bounds.Sublist Caps67u4.bounds)
  exact c694tree.paid (domain := p67.wheel) (blocks := c694bounds) (fun c h => Caps67u4.sound c (sub h)) 26 694 (by decide +kernel)
def c695bounds : List (ℕ × ℕ) := [(6580,1043),(6744,1065),(6928,1092),(7112,1121),(7320,1151),(7596,1185),(7896,1229),(8220,1278),(8536,1322),(8616,1331),(8684,1340),(8720,1346),(8828,1363),(8964,1384),(9124,1407),(9300,1432),(9508,1460),(9756,1492),(10012,1532),(10328,1572),(10680,1621),(11064,1677),(11396,1725)]
def c695tree : CapTree := (.slab .leaf .leaf)
theorem c695 : PaidIndex 26 695 := by
  have sub : c695bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c695bounds.Sublist Caps67u4.bounds)
  exact c695tree.paid (domain := p67.wheel) (blocks := c695bounds) (fun c h => Caps67u4.sound c (sub h)) 26 695 (by decide +kernel)
def c696bounds : List (ℕ × ℕ) := [(6396,1013),(6564,1040),(6752,1067),(6972,1098),(7200,1133),(7488,1171),(7804,1217),(8152,1269),(8240,1282),(8380,1299),(8420,1308),(8532,1321),(8712,1345),(8904,1374),(9092,1404),(9320,1434),(9588,1470),(9900,1511),(10232,1561),(10628,1614),(10996,1668)]
def c696tree : CapTree := (.slab .leaf .leaf)
theorem c696 : PaidIndex 26 696 := by
  have sub : c696bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c696bounds.Sublist Caps67u4.bounds)
  exact c696tree.paid (domain := p67.wheel) (blocks := c696bounds) (fun c h => Caps67u4.sound c (sub h)) 26 696 (by decide +kernel)
def c697bounds : List (ℕ × ℕ) := [(6148,980),(6284,999),(6448,1022),(6624,1048),(6820,1077),(7036,1109),(7264,1143),(7572,1181),(7908,1231),(7956,1238),(8064,1255),(8132,1266),(8184,1272),(8320,1291),(8476,1312),(8664,1337),(8852,1366),(9036,1396),(9256,1425),(9508,1460),(9796,1499),(10104,1545),(10460,1593),(10608,1611)]
def c697tree : CapTree := (.slab .leaf .leaf)
theorem c697 : PaidIndex 26 697 := by
  have sub : c697bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c697bounds.Sublist Caps67u4.bounds)
  exact c697tree.paid (domain := p67.wheel) (blocks := c697bounds) (fun c h => Caps67u4.sound c (sub h)) 26 697 (by decide +kernel)
def c698bounds : List (ℕ × ℕ) := [(5992,953),(6148,980),(6328,1005),(6540,1034),(6772,1069),(7024,1107),(7308,1149),(7656,1195),(7704,1202),(7844,1222),(7856,1223),(7992,1244),(8144,1268),(8324,1292),(8528,1320),(8760,1353),(8984,1389),(9256,1425),(9568,1468),(9948,1518),(10236,1562)]
def c698tree : CapTree := (.slab .leaf .leaf)
theorem c698 : PaidIndex 26 698 := by
  have sub : c698bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c698bounds.Sublist Caps67u4.bounds)
  exact c698tree.paid (domain := p67.wheel) (blocks := c698bounds) (fun c h => Caps67u4.sound c (sub h)) 26 698 (by decide +kernel)
def c699bounds : List (ℕ × ℕ) := [(5772,923),(5940,945),(6104,973),(6292,1000),(6512,1030),(6748,1066),(7008,1105),(7300,1148),(7412,1164),(7516,1177),(7588,1184),(7652,1194),(7800,1215),(7960,1239),(8120,1264),(8304,1290),(8520,1319),(8760,1353),(9000,1392),(9288,1430),(9636,1476),(9876,1508)]
def c699tree : CapTree := (.slab .leaf .leaf)
theorem c699 : PaidIndex 26 699 := by
  have sub : c699bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c699bounds.Sublist Caps67u4.bounds)
  exact c699tree.paid (domain := p67.wheel) (blocks := c699bounds) (fun c h => Caps67u4.sound c (sub h)) 26 699 (by decide +kernel)
def c700bounds : List (ℕ × ℕ) := [(5588,895),(5748,918),(5920,944),(6104,973),(6312,1003),(6556,1037),(6820,1077),(7112,1121),(7156,1128),(7240,1140),(7328,1154),(7332,1154),(7468,1169),(7620,1189),(7788,1214),(7972,1241),(8176,1271),(8400,1302),(8672,1339),(8952,1382),(9264,1427),(9528,1463)]
def c700tree : CapTree := (.slab .leaf .leaf)
theorem c700 : PaidIndex 26 700 := by
  have sub : c700bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c700bounds.Sublist Caps67u4.bounds)
  exact c700tree.paid (domain := p67.wheel) (blocks := c700bounds) (fun c h => Caps67u4.sound c (sub h)) 26 700 (by decide +kernel)
def c701bounds : List (ℕ × ℕ) := [(5388,871),(5544,891),(5740,917),(5964,949),(6204,986),(6480,1026),(6788,1072),(6948,1096),(7076,1114),(7204,1135),(7340,1156),(7516,1177),(7720,1206),(7956,1238),(8204,1276),(8496,1316),(8828,1363),(9192,1416)]
def c701tree : CapTree := (.slab .leaf .leaf)
theorem c701 : PaidIndex 26 701 := by
  have sub : c701bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c701bounds.Sublist Caps67u4.bounds)
  exact c701tree.paid (domain := p67.wheel) (blocks := c701bounds) (fun c h => Caps67u4.sound c (sub h)) 26 701 (by decide +kernel)
def c702bounds : List (ℕ × ℕ) := [(5220,844),(5364,865),(5532,889),(5736,916),(5964,949),(6216,988),(6512,1030),(6724,1061),(6836,1079),(6856,1081),(6988,1102),(7124,1123),(7268,1145),(7464,1168),(7676,1199),(7924,1234),(8188,1273),(8496,1316),(8832,1364),(8868,1370)]
def c702tree : CapTree := (.slab .leaf .leaf)
theorem c702 : PaidIndex 26 702 := by
  have sub : c702bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c702bounds.Sublist Caps67u4.bounds)
  exact c702tree.paid (domain := p67.wheel) (blocks := c702bounds) (fun c h => Caps67u4.sound c (sub h)) 26 702 (by decide +kernel)
def c703bounds : List (ℕ × ℕ) := [(5040,818),(5176,837),(5332,860),(5496,886),(5724,913),(5968,951),(6232,991),(6480,1026),(6540,1034),(6584,1044),(6604,1046),(6724,1061),(6872,1083),(7024,1107),(7192,1132),(7360,1159),(7600,1186),(7864,1225),(8140,1267),(8476,1312),(8556,1325)]
def c703tree : CapTree := (.slab .leaf .leaf)
theorem c703 : PaidIndex 26 703 := by
  have sub : c703bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c703bounds.Sublist Caps67u4.bounds)
  exact c703tree.paid (domain := p67.wheel) (blocks := c703bounds) (fun c h => Caps67u4.sound c (sub h)) 26 703 (by decide +kernel)
def c704bounds : List (ℕ × ℕ) := [(4876,792),(5000,811),(5136,831),(5280,853),(5436,878),(5644,904),(5880,938),(6140,978),(6256,993),(6360,1009),(6376,1011),(6480,1026),(6588,1045),(6736,1063),(6880,1086),(7044,1110),(7208,1136),(7404,1163),(7652,1194),(7924,1234),(8220,1278),(8256,1284)]
def c704tree : CapTree := (.slab .leaf .leaf)
theorem c704 : PaidIndex 26 704 := by
  have sub : c704bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c704bounds.Sublist Caps67u4.bounds)
  exact c704tree.paid (domain := p67.wheel) (blocks := c704bounds) (fun c h => Caps67u4.sound c (sub h)) 26 704 (by decide +kernel)
def c705bounds : List (ℕ × ℕ) := [(4720,768),(4840,788),(4980,808),(5136,831),(5296,857),(5488,884),(5736,916),(6008,957),(6040,963),(6140,978),(6160,981),(6264,994),(6400,1014),(6552,1036),(6724,1061),(6892,1088),(7084,1116),(7288,1147),(7532,1180),(7832,1219),(7964,1240)]
def c705tree : CapTree := (.slab .leaf .leaf)
theorem c705 : PaidIndex 26 705 := by
  have sub : c705bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c705bounds.Sublist Caps67u4.bounds)
  exact c705tree.paid (domain := p67.wheel) (blocks := c705bounds) (fun c h => Caps67u4.sound c (sub h)) 26 705 (by decide +kernel)
def c706bounds : List (ℕ × ℕ) := [(4548,743),(4652,759),(4776,776),(4912,797),(5048,820),(5196,842),(5368,867),(5592,896),(5824,930),(5836,933),(5916,943),(5948,947),(6012,958),(6104,973),(6216,988),(6336,1006),(6480,1026),(6628,1049),(6792,1073),(6976,1099),(7168,1129),(7364,1160),(7636,1192),(7684,1200)]
def c706tree : CapTree := (.slab .leaf .leaf)
theorem c706 : PaidIndex 26 706 := by
  have sub : c706bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c706bounds.Sublist Caps67u4.bounds)
  exact c706tree.paid (domain := p67.wheel) (blocks := c706bounds) (fun c h => Caps67u4.sound c (sub h)) 26 706 (by decide +kernel)
def c707bounds : List (ℕ × ℕ) := [(4452,730),(4548,743),(4652,759),(4776,776),(4912,797),(5048,820),(5200,843),(5368,867),(5592,896),(5728,914),(5748,918),(5808,927),(5888,940),(5992,953),(6096,970),(6208,987),(6328,1005),(6468,1024),(6612,1047),(6780,1070),(6972,1098),(7168,1129),(7392,1161),(7416,1165)]
def c707tree : CapTree := (.slab .leaf .leaf)
theorem c707 : PaidIndex 26 707 := by
  have sub : c707bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c707bounds.Sublist Caps67u4.bounds)
  exact c707tree.paid (domain := p67.wheel) (blocks := c707bounds) (fun c h => Caps67u4.sound c (sub h)) 26 707 (by decide +kernel)
def c708bounds : List (ℕ × ℕ) := [(4424,721),(4536,741),(4656,760),(4800,779),(4956,803),(5128,830),(5312,859),(5532,889),(5616,901),(5648,905),(5720,912),(5820,929),(5940,945),(6048,965),(6180,983),(6316,1004),(6480,1026),(6648,1053),(6852,1080),(7072,1113),(7284,1146)]
def c708tree : CapTree := (.slab .leaf .leaf)
theorem c708 : PaidIndex 26 708 := by
  have sub : c708bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c708bounds.Sublist Caps67u4.bounds)
  exact c708tree.paid (domain := p67.wheel) (blocks := c708bounds) (fun c h => Caps67u4.sound c (sub h)) 26 708 (by decide +kernel)
def c709bounds : List (ℕ × ℕ) := [(4276,699),(4384,718),(4500,736),(4640,755),(4800,779),(4968,806),(5164,835),(5368,867),(5396,873),(5444,879),(5500,887),(5552,893),(5592,896),(5708,911),(5824,930),(5964,949),(6100,972),(6264,994),(6440,1021),(6628,1049),(6852,1080),(7088,1117),(7152,1127)]
def c709tree : CapTree := (.slab .leaf .leaf)
theorem c709 : PaidIndex 26 709 := by
  have sub : c709bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c709bounds.Sublist Caps67u4.bounds)
  exact c709tree.paid (domain := p67.wheel) (blocks := c709bounds) (fun c h => Caps67u4.sound c (sub h)) 26 709 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨686, c686⟩,⟨687, c687⟩,⟨688, c688⟩,⟨689, c689⟩,⟨690, c690⟩,⟨691, c691⟩,⟨692, c692⟩,⟨693, c693⟩,⟨694, c694⟩,⟨695, c695⟩,⟨696, c696⟩,⟨697, c697⟩,⟨698, c698⟩,⟨699, c699⟩,⟨700, c700⟩,⟨701, c701⟩,⟨702, c702⟩,⟨703, c703⟩,⟨704, c704⟩,⟨705, c705⟩,⟨706, c706⟩,⟨707, c707⟩,⟨708, c708⟩,⟨709, c709⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c710bounds : List (ℕ × ℕ) := [(4036,660),(4044,662),(4052,663),(4060,664),(4066,665),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4242,689),(4298,695),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5186,831),(5310,850),(5466,871),(5664,896),(5880,929),(6114,964),(6392,1002),(6692,1048),(6901,1081)]
def c710tree : CapTree := .leaf
theorem c710 : PaidIndex 26 710 := by
  have sub : c710bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c710bounds.Sublist Caps67u1.bounds)
  exact c710tree.paid (domain := p67.wheel) (blocks := c710bounds) (fun c h => Caps67u1.sound c (sub h)) 26 710 (by decide +kernel)
def c711bounds : List (ℕ × ℕ) := [(3920,640),(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4326,700),(4382,711),(4436,720),(4500,730),(4580,740),(4652,753),(4734,765),(4822,779),(4928,793),(5042,811),(5180,829),(5324,852),(5502,876),(5720,905),(5964,941),(6256,981),(6560,1029),(6658,1046)]
def c711tree : CapTree := .leaf
theorem c711 : PaidIndex 26 711 := by
  have sub : c711bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c711bounds.Sublist Caps67u1.bounds)
  exact c711tree.paid (domain := p67.wheel) (blocks := c711bounds) (fun c h => Caps67u1.sound c (sub h)) 26 711 (by decide +kernel)
def c712bounds : List (ℕ × ℕ) := [(3782,619),(3796,623),(3812,625),(3840,628),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5880,929),(6152,968),(6424,1007)]
def c712tree : CapTree := .leaf
theorem c712 : PaidIndex 26 712 := by
  have sub : c712bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c712bounds.Sublist Caps67u1.bounds)
  exact c712tree.paid (domain := p67.wheel) (blocks := c712bounds) (fun c h => Caps67u1.sound c (sub h)) 26 712 (by decide +kernel)
def c713bounds : List (ℕ × ℕ) := [(3780,618),(3932,642),(4082,668),(4254,692),(4436,720),(4652,753),(4746,768),(4829,780),(4846,782),(4958,798),(5090,817),(5250,839),(5424,865),(5646,894),(5882,930),(6172,969),(6198,975)]
def c713tree : CapTree := (.slab .leaf .leaf)
theorem c713 : PaidIndex 26 713 := by
  have sub : c713bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c713bounds.Sublist Caps67u1.bounds)
  exact c713tree.paid (domain := p67.wheel) (blocks := c713bounds) (fun c h => Caps67u1.sound c (sub h)) 26 713 (by decide +kernel)
def c714bounds : List (ℕ × ℕ) := [(3638,599),(3782,619),(3946,644),(4112,672),(4326,700),(4552,737),(4622,744),(4664,755),(4720,763),(4838,780),(4960,799),(5112,819),(5280,844),(5468,872),(5710,903),(5970,943),(5979,947)]
def c714tree : CapTree := (.slab .leaf .leaf)
theorem c714 : PaidIndex 26 714 := by
  have sub : c714bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c714bounds.Sublist Caps67u1.bounds)
  exact c714tree.paid (domain := p67.wheel) (blocks := c714bounds) (fun c h => Caps67u1.sound c (sub h)) 26 714 (by decide +kernel)
def c715bounds : List (ℕ × ℕ) := [(3516,580),(3648,600),(3792,622),(3966,647),(4160,677),(4380,710),(4436,720),(4504,731),(4536,734),(4643,750),(4746,768),(4878,785),(5012,807),(5184,830),(5364,857),(5612,888),(5769,917)]
def c715tree : CapTree := (.slab .leaf .leaf)
theorem c715 : PaidIndex 26 715 := by
  have sub : c715bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c715bounds.Sublist Caps67u1.bounds)
  exact c715tree.paid (domain := p67.wheel) (blocks := c715bounds) (fun c h => Caps67u1.sound c (sub h)) 26 715 (by decide +kernel)
def c716bounds : List (ℕ × ℕ) := [(3390,563),(3518,581),(3666,603),(3840,628),(4026,658),(4246,690),(4310,698),(4351,706),(4427,717),(4548,736),(4686,756),(4822,779),(4980,802),(5176,828),(5376,861),(5566,883)]
def c716tree : CapTree := (.slab .leaf .leaf)
theorem c716 : PaidIndex 26 716 := by
  have sub : c716bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c716bounds.Sublist Caps67u1.bounds)
  exact c716tree.paid (domain := p67.wheel) (blocks := c716bounds) (fun c h => Caps67u1.sound c (sub h)) 26 716 (by decide +kernel)
def c717bounds : List (ℕ × ℕ) := [(3288,547),(3410,566),(3552,587),(3714,611),(3916,639),(4126,674),(4164,678),(4202,683),(4298,695),(4427,717),(4570,739),(4720,763),(4896,788),(5102,818),(5324,852),(5370,860)]
def c717tree : CapTree := (.slab .leaf .leaf)
theorem c717 : PaidIndex 26 717 := by
  have sub : c717bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c717bounds.Sublist Caps67u1.bounds)
  exact c717tree.paid (domain := p67.wheel) (blocks := c717bounds) (fun c h => Caps67u1.sound c (sub h)) 26 717 (by decide +kernel)
def c718bounds : List (ℕ × ℕ) := [(3162,529),(3278,545),(3400,565),(3546,586),(3714,611),(3920,640),(4010,655),(4059,664),(4104,670),(4224,686),(4356,706),(4494,728),(4643,750),(4802,776),(4984,803),(5181,830)]
def c718tree : CapTree := (.slab .leaf .leaf)
theorem c718 : PaidIndex 26 718 := by
  have sub : c718bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c718bounds.Sublist Caps67u1.bounds)
  exact c718tree.paid (domain := p67.wheel) (blocks := c718bounds) (fun c h => Caps67u1.sound c (sub h)) 26 718 (by decide +kernel)
def c719bounds : List (ℕ × ℕ) := [(3086,513),(3182,532),(3312,549),(3444,571),(3612,594),(3796,623),(3882,633),(3920,640),(3972,649),(4066,665),(4172,680),(4310,698),(4436,720),(4606,742),(4776,771),(4960,799),(4999,805)]
def c719tree : CapTree := (.slab .leaf .leaf)
theorem c719 : PaidIndex 26 719 := by
  have sub : c719bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c719bounds.Sublist Caps67u1.bounds)
  exact c719tree.paid (domain := p67.wheel) (blocks := c719bounds) (fun c h => Caps67u1.sound c (sub h)) 26 719 (by decide +kernel)
def c720bounds : List (ℕ × ℕ) := [(2882,483),(2892,484),(2910,486),(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4710,758),(4823,780)]
def c720tree : CapTree := .leaf
theorem c720 : PaidIndex 26 720 := by
  have sub : c720bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c720bounds.Sublist Caps67u1.bounds)
  exact c720tree.paid (domain := p67.wheel) (blocks := c720bounds) (fun c h => Caps67u1.sound c (sub h)) 26 720 (by decide +kernel)
def c721bounds : List (ℕ × ℕ) := [(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3766,617),(3894,635),(4020,657),(4164,678),(4334,702),(4504,731),(4653,754)]
def c721tree : CapTree := .leaf
theorem c721 : PaidIndex 26 721 := by
  have sub : c721bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c721bounds.Sublist Caps67u1.bounds)
  exact c721tree.paid (domain := p67.wheel) (blocks := c721bounds) (fun c h => Caps67u1.sound c (sub h)) 26 721 (by decide +kernel)
def c722bounds : List (ℕ × ℕ) := [(2780,468),(2906,485),(3048,507),(3180,531),(3336,554),(3504,577),(3520,582),(3532,584),(3586,593),(3680,606),(3792,622),(3924,641),(4060,664),(4230,687),(4412,715),(4489,728)]
def c722tree : CapTree := (.slab .leaf .leaf)
theorem c722 : PaidIndex 26 722 := by
  have sub : c722bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c722bounds.Sublist Caps67u1.bounds)
  exact c722tree.paid (domain := p67.wheel) (blocks := c722bounds) (fun c h => Caps67u1.sound c (sub h)) 26 722 (by decide +kernel)
def c723bounds : List (ℕ × ℕ) := [(2746,463),(2874,481),(3010,503),(3156,527),(3334,553),(3411,567),(3438,570),(3532,584),(3648,600),(3786,620),(3940,643),(4104,670),(4308,697),(4331,702)]
def c723tree : CapTree := (.slab .leaf .leaf)
theorem c723 : PaidIndex 26 723 := by
  have sub : c723bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c723bounds.Sublist Caps67u1.bounds)
  exact c723tree.paid (domain := p67.wheel) (blocks := c723bounds) (fun c h => Caps67u1.sound c (sub h)) 26 723 (by decide +kernel)
def c724bounds : List (ℕ × ℕ) := [(2690,455),(2802,471),(2946,491),(3108,516),(3276,544),(3353,559),(3360,560),(3444,571),(3542,585),(3660,602),(3792,622),(3946,644),(4106,671),(4255,694)]
def c724tree : CapTree := (.slab .leaf .leaf)
theorem c724 : PaidIndex 26 724 := by
  have sub : c724bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c724bounds.Sublist Caps67u1.bounds)
  exact c724tree.paid (domain := p67.wheel) (blocks := c724bounds) (fun c h => Caps67u1.sound c (sub h)) 26 724 (by decide +kernel)
def c725bounds : List (ℕ × ℕ) := [(2528,429),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(4070,666),(4179,682)]
def c725tree : CapTree := .leaf
theorem c725 : PaidIndex 26 725 := by
  have sub : c725bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c725bounds.Sublist Caps67u1.bounds)
  exact c725tree.paid (domain := p67.wheel) (blocks := c725bounds) (fun c h => Caps67u1.sound c (sub h)) 26 725 (by decide +kernel)
def c726bounds : List (ℕ × ℕ) := [(2456,415),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(4032,659)]
def c726tree : CapTree := .leaf
theorem c726 : PaidIndex 26 726 := by
  have sub : c726bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c726bounds.Sublist Caps67u1.bounds)
  exact c726tree.paid (domain := p67.wheel) (blocks := c726bounds) (fun c h => Caps67u1.sound c (sub h)) 26 726 (by decide +kernel)
def c727bounds : List (ℕ × ℕ) := [(2370,402),(2386,405),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2604,442),(2630,445),(2650,450),(2680,453),(2712,458),(2750,464),(2798,470),(2846,479),(2924,487),(2994,500),(3084,512),(3158,528),(3240,540),(3336,554),(3444,571),(3566,589),(3710,610),(3890,634)]
def c727tree : CapTree := .leaf
theorem c727 : PaidIndex 26 727 := by
  have sub : c727bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c727bounds.Sublist Caps67u1.bounds)
  exact c727tree.paid (domain := p67.wheel) (blocks := c727bounds) (fun c h => Caps67u1.sound c (sub h)) 26 727 (by decide +kernel)
def c728bounds : List (ℕ × ℕ) := [(2288,389),(2312,392),(2330,396),(2360,400),(2386,405),(2430,409),(2466,417),(2490,423),(2506,427),(2532,430),(2562,434),(2594,439),(2630,445),(2670,451),(2712,458),(2762,465),(2820,474),(2892,484),(2982,496),(3072,511),(3156,527),(3246,541),(3347,556),(3458,574),(3586,593),(3750,615),(3753,617)]
def c728tree : CapTree := .leaf
theorem c728 : PaidIndex 26 728 := by
  have sub : c728bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c728bounds.Sublist Caps67u1.bounds)
  exact c728tree.paid (domain := p67.wheel) (blocks := c728bounds) (fun c h => Caps67u1.sound c (sub h)) 26 728 (by decide +kernel)
def c729bounds : List (ℕ × ℕ) := [(2296,390),(2406,407),(2506,427),(2630,445),(2774,467),(2838,477),(2867,480),(2934,489),(3024,505),(3131,520),(3236,539),(3347,556),(3500,576),(3621,597)]
def c729tree : CapTree := (.slab .leaf .leaf)
theorem c729 : PaidIndex 26 729 := by
  have sub : c729bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c729bounds.Sublist Caps67u1.bounds)
  exact c729tree.paid (domain := p67.wheel) (blocks := c729bounds) (fun c h => Caps67u1.sound c (sub h)) 26 729 (by decide +kernel)
def c730bounds : List (ℕ × ℕ) := [(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2436,410),(2483,420),(2528,429),(2586,437),(2640,447),(2694,456),(2772,466),(2846,479),(2948,492),(3066,510),(3170,530),(3290,548),(3428,569),(3494,576)]
def c730tree : CapTree := .leaf
theorem c730 : PaidIndex 26 730 := by
  have sub : c730bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c730bounds.Sublist Caps67u1.bounds)
  exact c730tree.paid (domain := p67.wheel) (blocks := c730bounds) (fun c h => Caps67u1.sound c (sub h)) 26 730 (by decide +kernel)
def c731bounds : List (ℕ × ℕ) := [(2126,366),(2220,380),(2330,396),(2462,416),(2598,440),(2640,447),(2675,453),(2702,457),(2780,468),(2880,482),(2990,499),(3116,518),(3240,540),(3371,561)]
def c731tree : CapTree := (.slab .leaf .leaf)
theorem c731 : PaidIndex 26 731 := by
  have sub : c731bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c731bounds.Sublist Caps67u1.bounds)
  exact c731tree.paid (domain := p67.wheel) (blocks := c731bounds) (fun c h => Caps67u1.sound c (sub h)) 26 731 (by decide +kernel)
def c732bounds : List (ℕ × ℕ) := [(2050,356),(2136,368),(2246,383),(2376,403),(2502,426),(2562,434),(2584,437),(2636,446),(2716,459),(2816,473),(2940,490),(3084,512),(3216,537),(3252,542)]
def c732tree : CapTree := (.slab .leaf .leaf)
theorem c732 : PaidIndex 26 732 := by
  have sub : c732bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c732bounds.Sublist Caps67u1.bounds)
  exact c732tree.paid (domain := p67.wheel) (blocks := c732bounds) (fun c h => Caps67u1.sound c (sub h)) 26 732 (by decide +kernel)
def c733bounds : List (ℕ × ℕ) := [(1936,336),(1956,339),(1966,342),(1982,344),(1994,347),(2004,349),(2016,351),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2226,381),(2296,390),(2370,402),(2456,415),(2532,430),(2614,443),(2712,458),(2826,475),(2972,495),(3131,520),(3138,523)]
def c733tree : CapTree := .leaf
theorem c733 : PaidIndex 26 733 := by
  have sub : c733bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c733bounds.Sublist Caps67u1.bounds)
  exact c733tree.paid (domain := p67.wheel) (blocks := c733bounds) (fun c h => Caps67u1.sound c (sub h)) 26 733 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨710, c710⟩,⟨711, c711⟩,⟨712, c712⟩,⟨713, c713⟩,⟨714, c714⟩,⟨715, c715⟩,⟨716, c716⟩,⟨717, c717⟩,⟨718, c718⟩,⟨719, c719⟩,⟨720, c720⟩,⟨721, c721⟩,⟨722, c722⟩,⟨723, c723⟩,⟨724, c724⟩,⟨725, c725⟩,⟨726, c726⟩,⟨727, c727⟩,⟨728, c728⟩,⟨729, c729⟩,⟨730, c730⟩,⟨731, c731⟩,⟨732, c732⟩,⟨733, c733⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c734bounds : List (ℕ × ℕ) := [(1932,335),(2004,349),(2100,362),(2202,379),(2342,398),(2410,408),(2484,422),(2568,435),(2650,450),(2750,464),(2880,482),(3014,504),(3027,506)]
def c734tree : CapTree := (.slab .leaf .leaf)
theorem c734 : PaidIndex 26 734 := by
  have sub : c734bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c734bounds.Sublist Caps67u1.bounds)
  exact c734tree.paid (domain := p67.wheel) (blocks := c734bounds) (fun c h => Caps67u1.sound c (sub h)) 26 734 (by decide +kernel)
def c735bounds : List (ℕ × ℕ) := [(1854,324),(1932,335),(2004,349),(2100,362),(2202,379),(2322,394),(2328,396),(2406,407),(2484,422),(2568,435),(2650,450),(2750,464),(2880,482),(2921,487)]
def c735tree : CapTree := (.slab .leaf .leaf)
theorem c735 : PaidIndex 26 735 := by
  have sub : c735bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c735bounds.Sublist Caps67u1.bounds)
  exact c735tree.paid (domain := p67.wheel) (blocks := c735bounds) (fun c h => Caps67u1.sound c (sub h)) 26 735 (by decide +kernel)
def c736bounds : List (ℕ × ℕ) := [(1802,314),(1872,326),(1956,339),(2034,354),(2136,368),(2226,381),(2248,384),(2310,391),(2390,406),(2483,420),(2582,436),(2680,453),(2802,471),(2818,474)]
def c736tree : CapTree := (.slab .leaf .leaf)
theorem c736 : PaidIndex 26 736 := by
  have sub : c736bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c736bounds.Sublist Caps67u1.bounds)
  exact c736tree.paid (domain := p67.wheel) (blocks := c736bounds) (fun c h => Caps67u1.sound c (sub h)) 26 736 (by decide +kernel)
def c737bounds : List (ℕ × ℕ) := [(1742,304),(1812,316),(1890,329),(1970,343),(2060,357),(2148,369),(2172,373),(2198,378),(2274,387),(2360,400),(2456,415),(2552,432),(2646,449),(2719,460)]
def c737tree : CapTree := (.slab .leaf .leaf)
theorem c737 : PaidIndex 26 737 := by
  have sub : c737bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c737bounds.Sublist Caps67u1.bounds)
  exact c737tree.paid (domain := p67.wheel) (blocks := c737bounds) (fun c h => Caps67u1.sound c (sub h)) 26 737 (by decide +kernel)
def c738bounds : List (ℕ × ℕ) := [(1688,295),(1760,307),(1828,320),(1902,333),(1992,346),(2064,358),(2097,362),(2116,364),(2178,374),(2256,385),(2342,398),(2454,414),(2556,433),(2623,445)]
def c738tree : CapTree := (.slab .leaf .leaf)
theorem c738 : PaidIndex 26 738 := by
  have sub : c738bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c738bounds.Sublist Caps67u1.bounds)
  exact c738tree.paid (domain := p67.wheel) (blocks := c738bounds) (fun c h => Caps67u1.sound c (sub h)) 26 738 (by decide +kernel)
def c739bounds : List (ℕ × ℕ) := [(1652,290),(1726,301),(1802,314),(1882,328),(1970,343),(2020,352),(2026,354),(2060,357),(2116,364),(2178,374),(2256,385),(2352,399),(2462,416),(2531,430)]
def c739tree : CapTree := (.slab .leaf .leaf)
theorem c739 : PaidIndex 26 739 := by
  have sub : c739bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c739bounds.Sublist Caps67u1.bounds)
  exact c739tree.paid (domain := p67.wheel) (blocks := c739bounds) (fun c h => Caps67u1.sound c (sub h)) 26 739 (by decide +kernel)
def c740bounds : List (ℕ × ℕ) := [(1622,286),(1692,296),(1764,308),(1830,321),(1922,334),(1991,346),(1992,346),(2020,352),(2060,357),(2116,364),(2178,374),(2256,385),(2352,399),(2462,416),(2486,423)]
def c740tree : CapTree := (.slab .leaf .leaf)
theorem c740 : PaidIndex 26 740 := by
  have sub : c740bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c740bounds.Sublist Caps67u1.bounds)
  exact c740tree.paid (domain := p67.wheel) (blocks := c740bounds) (fun c h => Caps67u1.sound c (sub h)) 26 740 (by decide +kernel)
def c741bounds : List (ℕ × ℕ) := [(1566,277),(1622,286),(1692,296),(1770,309),(1850,323),(1932,335),(1944,338),(1957,340),(1966,342),(2000,348),(2034,354),(2076,360),(2136,368),(2198,378),(2288,389),(2386,405),(2442,412)]
def c741tree : CapTree := (.slab .leaf .leaf)
theorem c741 : PaidIndex 26 741 := by
  have sub : c741bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps67u1.bounds)
  exact c741tree.paid (domain := p67.wheel) (blocks := c741bounds) (fun c h => Caps67u1.sound c (sub h)) 26 741 (by decide +kernel)
def c742bounds : List (ℕ × ℕ) := [(1500,262),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2050,356),(2126,366),(2220,380),(2336,397),(2356,400)]
def c742tree : CapTree := .leaf
theorem c742 : PaidIndex 26 742 := by
  have sub : c742bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps67u1.bounds)
  exact c742tree.paid (domain := p67.wheel) (blocks := c742bounds) (fun c h => Caps67u1.sound c (sub h)) 26 742 (by decide +kernel)
def c743bounds : List (ℕ × ℕ) := [(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2256,385),(2273,387)]
def c743tree : CapTree := .leaf
theorem c743 : PaidIndex 26 743 := by
  have sub : c743bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps67u1.bounds)
  exact c743tree.paid (domain := p67.wheel) (blocks := c743bounds) (fun c h => Caps67u1.sound c (sub h)) 26 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(1404,245),(1442,251),(1482,258),(1526,265),(1542,273),(1562,276),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2193,377)]
def c744tree : CapTree := .leaf
theorem c744 : PaidIndex 26 744 := by
  have sub : c744bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps67u1.bounds)
  exact c744tree.paid (domain := p67.wheel) (blocks := c744bounds) (fun c h => Caps67u1.sound c (sub h)) 26 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2064,358),(2116,364)]
def c745tree : CapTree := .leaf
theorem c745 : PaidIndex 26 745 := by
  have sub : c745bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps67u1.bounds)
  exact c745tree.paid (domain := p67.wheel) (blocks := c745bounds) (fun c h => Caps67u1.sound c (sub h)) 26 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(1314,229),(1346,235),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2041,356)]
def c746tree : CapTree := .leaf
theorem c746 : PaidIndex 26 746 := by
  have sub : c746bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps67u1.bounds)
  exact c746tree.paid (domain := p67.wheel) (blocks := c746bounds) (fun c h => Caps67u1.sound c (sub h)) 26 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(1266,222),(1302,227),(1344,234),(1376,241),(1412,247),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1650,289),(1692,296),(1742,304),(1784,313),(1830,321),(1890,329),(1958,340),(1970,343)]
def c747tree : CapTree := .leaf
theorem c747 : PaidIndex 26 747 := by
  have sub : c747bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps67u1.bounds)
  exact c747tree.paid (domain := p67.wheel) (blocks := c747bounds) (fun c h => Caps67u1.sound c (sub h)) 26 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(1220,215),(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1696,297),(1750,305),(1806,315),(1866,325),(1900,333)]
def c748tree : CapTree := .leaf
theorem c748 : PaidIndex 26 748 := by
  have sub : c748bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps67u1.bounds)
  exact c748tree.paid (domain := p67.wheel) (blocks := c748bounds) (fun c h => Caps67u1.sound c (sub h)) 26 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(1186,208),(1218,214),(1248,219),(1284,225),(1322,231),(1362,237),(1404,245),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1756,306),(1812,316),(1833,323)]
def c749tree : CapTree := .leaf
theorem c749 : PaidIndex 26 749 := by
  have sub : c749bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps67u1.bounds)
  exact c749tree.paid (domain := p67.wheel) (blocks := c749bounds) (fun c h => Caps67u1.sound c (sub h)) 26 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1652,290),(1700,298),(1760,307),(1769,309)]
def c750tree : CapTree := .leaf
theorem c750 : PaidIndex 26 750 := by
  have sub : c750bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps67u1.bounds)
  exact c750tree.paid (domain := p67.wheel) (blocks := c750bounds) (fun c h => Caps67u1.sound c (sub h)) 26 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(1110,196),(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1652,290),(1706,299),(1707,300)]
def c751tree : CapTree := .leaf
theorem c751 : PaidIndex 26 751 := by
  have sub : c751bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps67u1.bounds)
  exact c751tree.paid (domain := p67.wheel) (blocks := c751bounds) (fun c h => Caps67u1.sound c (sub h)) 26 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(1068,189),(1092,193),(1122,198),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1362,237),(1412,247),(1470,256),(1530,266),(1566,277),(1606,284),(1647,289)]
def c752tree : CapTree := .leaf
theorem c752 : PaidIndex 26 752 := by
  have sub : c752bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps67u1.bounds)
  exact c752tree.paid (domain := p67.wheel) (blocks := c752bounds) (fun c h => Caps67u1.sound c (sub h)) 26 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(1026,184),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1535,267),(1572,279),(1589,282)]
def c753tree : CapTree := .leaf
theorem c753 : PaidIndex 26 753 := by
  have sub : c753bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps67u1.bounds)
  exact c753tree.paid (domain := p67.wheel) (blocks := c753bounds) (fun c h => Caps67u1.sound c (sub h)) 26 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1533,267)]
def c754tree : CapTree := .leaf
theorem c754 : PaidIndex 26 754 := by
  have sub : c754bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps67u1.bounds)
  exact c754tree.paid (domain := p67.wheel) (blocks := c754bounds) (fun c h => Caps67u1.sound c (sub h)) 26 754 (by decide +kernel)
def c755bounds : List (ℕ × ℕ) := [(980,175),(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1278,224),(1332,232),(1386,242),(1448,252),(1479,258)]
def c755tree : CapTree := .leaf
theorem c755 : PaidIndex 26 755 := by
  have sub : c755bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps67u1.bounds)
  exact c755tree.paid (domain := p67.wheel) (blocks := c755bounds) (fun c h => Caps67u1.sound c (sub h)) 26 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(966,172),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1110,196),(1136,202),(1180,207),(1220,215),(1266,222),(1320,230),(1370,240),(1430,249),(1453,253)]
def c756tree : CapTree := .leaf
theorem c756 : PaidIndex 26 756 := by
  have sub : c756bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps67u1.bounds)
  exact c756tree.paid (domain := p67.wheel) (blocks := c756bounds) (fun c h => Caps67u1.sound c (sub h)) 26 756 (by decide +kernel)
def c757bounds : List (ℕ × ℕ) := [(932,167),(952,170),(968,173),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1232,217),(1284,225),(1344,234),(1404,245),(1427,249)]
def c757tree : CapTree := .leaf
theorem c757 : PaidIndex 26 757 := by
  have sub : c757bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps67u1.bounds)
  exact c757tree.paid (domain := p67.wheel) (blocks := c757bounds) (fun c h => Caps67u1.sound c (sub h)) 26 757 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨734, c734⟩,⟨735, c735⟩,⟨736, c736⟩,⟨737, c737⟩,⟨738, c738⟩,⟨739, c739⟩,⟨740, c740⟩,⟨741, c741⟩,⟨742, c742⟩,⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩,⟨755, c755⟩,⟨756, c756⟩,⟨757, c757⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c758bounds : List (ℕ × ℕ) := [(890,161),(902,163),(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1346,235),(1377,242)]
def c758tree : CapTree := .leaf
theorem c758 : PaidIndex 26 758 := by
  have sub : c758bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps67u1.bounds)
  exact c758tree.paid (domain := p67.wheel) (blocks := c758bounds) (fun c h => Caps67u1.sound c (sub h)) 26 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(866,157),(876,159),(890,161),(902,163),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1124,199),(1172,206),(1220,215),(1278,224),(1328,232)]
def c759tree : CapTree := .leaf
theorem c759 : PaidIndex 26 759 := by
  have sub : c759bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps67u1.bounds)
  exact c759tree.paid (domain := p67.wheel) (blocks := c759bounds) (fun c h => Caps67u1.sound c (sub h)) 26 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(838,152),(848,154),(860,156),(872,158),(890,161),(908,164),(932,167),(966,172),(998,178),(1026,184),(1068,189),(1116,197),(1172,206),(1230,216),(1281,225)]
def c760tree : CapTree := .leaf
theorem c760 : PaidIndex 26 760 := by
  have sub : c760bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps67u1.bounds)
  exact c760tree.paid (domain := p67.wheel) (blocks := c760bounds) (fun c h => Caps67u1.sound c (sub h)) 26 760 (by decide +kernel)
def c761bounds : List (ℕ × ℕ) := [(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1230,216),(1236,218)]
def c761tree : CapTree := .leaf
theorem c761 : PaidIndex 26 761 := by
  have sub : c761bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps67u1.bounds)
  exact c761tree.paid (domain := p67.wheel) (blocks := c761bounds) (fun c h => Caps67u1.sound c (sub h)) 26 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1193,210)]
def c762tree : CapTree := .leaf
theorem c762 : PaidIndex 26 762 := by
  have sub : c762bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps67u1.bounds)
  exact c762tree.paid (domain := p67.wheel) (blocks := c762bounds) (fun c h => Caps67u1.sound c (sub h)) 26 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1151,204)]
def c763tree : CapTree := .leaf
theorem c763 : PaidIndex 26 763 := by
  have sub : c763bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps67u1.bounds)
  exact c763tree.paid (domain := p67.wheel) (blocks := c763bounds) (fun c h => Caps67u1.sound c (sub h)) 26 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1110,196)]
def c764tree : CapTree := .leaf
theorem c764 : PaidIndex 26 764 := by
  have sub : c764bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps67u1.bounds)
  exact c764tree.paid (domain := p67.wheel) (blocks := c764bounds) (fun c h => Caps67u1.sound c (sub h)) 26 764 (by decide +kernel)
def c765bounds : List (ℕ × ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1071,191)]
def c765tree : CapTree := .leaf
theorem c765 : PaidIndex 26 765 := by
  have sub : c765bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps67u1.bounds)
  exact c765tree.paid (domain := p67.wheel) (blocks := c765bounds) (fun c h => Caps67u1.sound c (sub h)) 26 765 (by decide +kernel)
def c766bounds : List (ℕ × ℕ) := [(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(936,168),(976,174),(1020,182),(1034,185)]
def c766tree : CapTree := .leaf
theorem c766 : PaidIndex 26 766 := by
  have sub : c766bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps67u1.bounds)
  exact c766tree.paid (domain := p67.wheel) (blocks := c766bounds) (fun c h => Caps67u1.sound c (sub h)) 26 766 (by decide +kernel)
def c767bounds : List (ℕ × ℕ) := [(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(976,174),(997,178)]
def c767tree : CapTree := .leaf
theorem c767 : PaidIndex 26 767 := by
  have sub : c767bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps67u1.bounds)
  exact c767tree.paid (domain := p67.wheel) (blocks := c767bounds) (fun c h => Caps67u1.sound c (sub h)) 26 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(962,172)]
def c768tree : CapTree := .leaf
theorem c768 : PaidIndex 26 768 := by
  have sub : c768bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps67u1.bounds)
  exact c768tree.paid (domain := p67.wheel) (blocks := c768bounds) (fun c h => Caps67u1.sound c (sub h)) 26 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(744,136),(762,139),(788,143),(812,148),(838,152),(866,157),(900,162),(928,166)]
def c769tree : CapTree := .leaf
theorem c769 : PaidIndex 26 769 := by
  have sub : c769bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps67u1.bounds)
  exact c769tree.paid (domain := p67.wheel) (blocks := c769bounds) (fun c h => Caps67u1.sound c (sub h)) 26 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(872,158),(896,162)]
def c770tree : CapTree := .leaf
theorem c770 : PaidIndex 26 770 := by
  have sub : c770bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps67u1.bounds)
  exact c770tree.paid (domain := p67.wheel) (blocks := c770bounds) (fun c h => Caps67u1.sound c (sub h)) 26 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(864,157)]
def c771tree : CapTree := .leaf
theorem c771 : PaidIndex 26 771 := by
  have sub : c771bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps67u1.bounds)
  exact c771tree.paid (domain := p67.wheel) (blocks := c771bounds) (fun c h => Caps67u1.sound c (sub h)) 26 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(634,117),(648,119),(660,122),(672,124),(686,127),(702,129),(720,132),(744,136),(768,140),(800,145),(828,151),(849,155)]
def c772tree : CapTree := .leaf
theorem c772 : PaidIndex 26 772 := by
  have sub : c772bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps67u1.bounds)
  exact c772tree.paid (domain := p67.wheel) (blocks := c772bounds) (fun c h => Caps67u1.sound c (sub h)) 26 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(818,150),(834,152)]
def c773tree : CapTree := .leaf
theorem c773 : PaidIndex 26 773 := by
  have sub : c773bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps67u1.bounds)
  exact c773tree.paid (domain := p67.wheel) (blocks := c773bounds) (fun c h => Caps67u1.sound c (sub h)) 26 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(805,146)]
def c774tree : CapTree := .leaf
theorem c774 : PaidIndex 26 774 := by
  have sub : c774bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps67u1.bounds)
  exact c774tree.paid (domain := p67.wheel) (blocks := c774bounds) (fun c h => Caps67u1.sound c (sub h)) 26 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(776,142)]
def c775tree : CapTree := .leaf
theorem c775 : PaidIndex 26 775 := by
  have sub : c775bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps67u1.bounds)
  exact c775tree.paid (domain := p67.wheel) (blocks := c775bounds) (fun c h => Caps67u1.sound c (sub h)) 26 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(749,137)]
def c776tree : CapTree := .leaf
theorem c776 : PaidIndex 26 776 := by
  have sub : c776bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps67u1.bounds)
  exact c776tree.paid (domain := p67.wheel) (blocks := c776bounds) (fun c h => Caps67u1.sound c (sub h)) 26 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(634,117),(660,122),(686,127),(720,132),(723,133)]
def c777tree : CapTree := .leaf
theorem c777 : PaidIndex 26 777 := by
  have sub : c777bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps67u1.bounds)
  exact c777tree.paid (domain := p67.wheel) (blocks := c777bounds) (fun c h => Caps67u1.sound c (sub h)) 26 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(686,127),(697,129)]
def c778tree : CapTree := .leaf
theorem c778 : PaidIndex 26 778 := by
  have sub : c778bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps67u1.bounds)
  exact c778tree.paid (domain := p67.wheel) (blocks := c778bounds) (fun c h => Caps67u1.sound c (sub h)) 26 778 (by decide +kernel)
def c779bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(650,120),(673,125)]
def c779tree : CapTree := .leaf
theorem c779 : PaidIndex 26 779 := by
  have sub : c779bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps67u1.bounds)
  exact c779tree.paid (domain := p67.wheel) (blocks := c779bounds) (fun c h => Caps67u1.sound c (sub h)) 26 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(649,120)]
def c780tree : CapTree := .leaf
theorem c780 : PaidIndex 26 780 := by
  have sub : c780bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps67u1.bounds)
  exact c780tree.paid (domain := p67.wheel) (blocks := c780bounds) (fun c h => Caps67u1.sound c (sub h)) 26 780 (by decide +kernel)
def c781bounds : List (ℕ × ℕ) := [(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(626,116)]
def c781tree : CapTree := .leaf
theorem c781 : PaidIndex 26 781 := by
  have sub : c781bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps67u1.bounds)
  exact c781tree.paid (domain := p67.wheel) (blocks := c781bounds) (fun c h => Caps67u1.sound c (sub h)) 26 781 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩,⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩,⟨765, c765⟩,⟨766, c766⟩,⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩,⟨779, c779⟩,⟨780, c780⟩,⟨781, c781⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c782bounds : List (ℕ × ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(604,113)]
def c782tree : CapTree := .leaf
theorem c782 : PaidIndex 26 782 := by
  have sub : c782bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps67u1.bounds)
  exact c782tree.paid (domain := p67.wheel) (blocks := c782bounds) (fun c h => Caps67u1.sound c (sub h)) 26 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(583,109)]
def c783tree : CapTree := .leaf
theorem c783 : PaidIndex 26 783 := by
  have sub : c783bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps67u1.bounds)
  exact c783tree.paid (domain := p67.wheel) (blocks := c783bounds) (fun c h => Caps67u1.sound c (sub h)) 26 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(562,106)]
def c784tree : CapTree := .leaf
theorem c784 : PaidIndex 26 784 := by
  have sub : c784bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps67u1.bounds)
  exact c784tree.paid (domain := p67.wheel) (blocks := c784bounds) (fun c h => Caps67u1.sound c (sub h)) 26 784 (by decide +kernel)
def c785bounds : List (ℕ × ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(543,102)]
def c785tree : CapTree := .leaf
theorem c785 : PaidIndex 26 785 := by
  have sub : c785bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps67u1.bounds)
  exact c785tree.paid (domain := p67.wheel) (blocks := c785bounds) (fun c h => Caps67u1.sound c (sub h)) 26 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 26 786 := by
  have sub : c786bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps67u1.bounds)
  exact c786tree.paid (domain := p67.wheel) (blocks := c786bounds) (fun c h => Caps67u1.sound c (sub h)) 26 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(505,95)]
def c787tree : CapTree := .leaf
theorem c787 : PaidIndex 26 787 := by
  have sub : c787bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps67u1.bounds)
  exact c787tree.paid (domain := p67.wheel) (blocks := c787bounds) (fun c h => Caps67u1.sound c (sub h)) 26 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(496,94)]
def c788tree : CapTree := .leaf
theorem c788 : PaidIndex 26 788 := by
  have sub : c788bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps67u1.bounds)
  exact c788tree.paid (domain := p67.wheel) (blocks := c788bounds) (fun c h => Caps67u1.sound c (sub h)) 26 788 (by decide +kernel)
def c789bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(487,93)]
def c789tree : CapTree := .leaf
theorem c789 : PaidIndex 26 789 := by
  have sub : c789bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps67u1.bounds)
  exact c789tree.paid (domain := p67.wheel) (blocks := c789bounds) (fun c h => Caps67u1.sound c (sub h)) 26 789 (by decide +kernel)
def c790bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(410,78),(422,80),(438,83),(450,86),(462,88),(470,89)]
def c790tree : CapTree := .leaf
theorem c790 : PaidIndex 26 790 := by
  have sub : c790bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps67u1.bounds)
  exact c790tree.paid (domain := p67.wheel) (blocks := c790bounds) (fun c h => Caps67u1.sound c (sub h)) 26 790 (by decide +kernel)
def c791bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(392,75),(410,78),(426,81),(440,84),(452,87),(454,88)]
def c791tree : CapTree := .leaf
theorem c791 : PaidIndex 26 791 := by
  have sub : c791bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps67u1.bounds)
  exact c791tree.paid (domain := p67.wheel) (blocks := c791bounds) (fun c h => Caps67u1.sound c (sub h)) 26 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(420,79),(438,83)]
def c792tree : CapTree := .leaf
theorem c792 : PaidIndex 26 792 := by
  have sub : c792bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps67u1.bounds)
  exact c792tree.paid (domain := p67.wheel) (blocks := c792bounds) (fun c h => Caps67u1.sound c (sub h)) 26 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(420,79),(422,80)]
def c793tree : CapTree := .leaf
theorem c793 : PaidIndex 26 793 := by
  have sub : c793bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps67u1.bounds)
  exact c793tree.paid (domain := p67.wheel) (blocks := c793bounds) (fun c h => Caps67u1.sound c (sub h)) 26 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(366,70),(390,74),(408,78)]
def c794tree : CapTree := .leaf
theorem c794 : PaidIndex 26 794 := by
  have sub : c794bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps67u1.bounds)
  exact c794tree.paid (domain := p67.wheel) (blocks := c794bounds) (fun c h => Caps67u1.sound c (sub h)) 26 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(393,76)]
def c795tree : CapTree := .leaf
theorem c795 : PaidIndex 26 795 := by
  have sub : c795bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps67u1.bounds)
  exact c795tree.paid (domain := p67.wheel) (blocks := c795bounds) (fun c h => Caps67u1.sound c (sub h)) 26 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(379,73)]
def c796tree : CapTree := .leaf
theorem c796 : PaidIndex 26 796 := by
  have sub : c796bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps67u1.bounds)
  exact c796tree.paid (domain := p67.wheel) (blocks := c796bounds) (fun c h => Caps67u1.sound c (sub h)) 26 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70)]
def c797tree : CapTree := .leaf
theorem c797 : PaidIndex 26 797 := by
  have sub : c797bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps67u1.bounds)
  exact c797tree.paid (domain := p67.wheel) (blocks := c797bounds) (fun c h => Caps67u1.sound c (sub h)) 26 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(353,68)]
def c798tree : CapTree := .leaf
theorem c798 : PaidIndex 26 798 := by
  have sub : c798bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps67u1.bounds)
  exact c798tree.paid (domain := p67.wheel) (blocks := c798bounds) (fun c h => Caps67u1.sound c (sub h)) 26 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(341,66)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 26 799 := by
  have sub : c799bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps67u1.bounds)
  exact c799tree.paid (domain := p67.wheel) (blocks := c799bounds) (fun c h => Caps67u1.sound c (sub h)) 26 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(310,61),(329,64)]
def c800tree : CapTree := .leaf
theorem c800 : PaidIndex 26 800 := by
  have sub : c800bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps67u1.bounds)
  exact c800tree.paid (domain := p67.wheel) (blocks := c800bounds) (fun c h => Caps67u1.sound c (sub h)) 26 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(266,53),(278,56),(296,58),(317,62)]
def c801tree : CapTree := .leaf
theorem c801 : PaidIndex 26 801 := by
  have sub : c801bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps67u1.bounds)
  exact c801tree.paid (domain := p67.wheel) (blocks := c801bounds) (fun c h => Caps67u1.sound c (sub h)) 26 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(278,56),(300,59),(306,61)]
def c802tree : CapTree := .leaf
theorem c802 : PaidIndex 26 802 := by
  have sub : c802bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps67u1.bounds)
  exact c802tree.paid (domain := p67.wheel) (blocks := c802bounds) (fun c h => Caps67u1.sound c (sub h)) 26 802 (by decide +kernel)
def c803bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(295,58)]
def c803tree : CapTree := .leaf
theorem c803 : PaidIndex 26 803 := by
  have sub : c803bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps67u1.bounds)
  exact c803tree.paid (domain := p67.wheel) (blocks := c803bounds) (fun c h => Caps67u1.sound c (sub h)) 26 803 (by decide +kernel)
def c804bounds : List (ℕ × ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(290,58)]
def c804tree : CapTree := .leaf
theorem c804 : PaidIndex 26 804 := by
  have sub : c804bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c804bounds.Sublist Caps67u1.bounds)
  exact c804tree.paid (domain := p67.wheel) (blocks := c804bounds) (fun c h => Caps67u1.sound c (sub h)) 26 804 (by decide +kernel)
def c805bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(285,57)]
def c805tree : CapTree := .leaf
theorem c805 : PaidIndex 26 805 := by
  have sub : c805bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c805bounds.Sublist Caps67u1.bounds)
  exact c805tree.paid (domain := p67.wheel) (blocks := c805bounds) (fun c h => Caps67u1.sound c (sub h)) 26 805 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩,⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩,⟨789, c789⟩,⟨790, c790⟩,⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩,⟨803, c803⟩,⟨804, c804⟩,⟨805, c805⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c806bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(275,56)]
def c806tree : CapTree := .leaf
theorem c806 : PaidIndex 26 806 := by
  have sub : c806bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c806bounds.Sublist Caps67u1.bounds)
  exact c806tree.paid (domain := p67.wheel) (blocks := c806bounds) (fun c h => Caps67u1.sound c (sub h)) 26 806 (by decide +kernel)
def c807bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(265,53)]
def c807tree : CapTree := .leaf
theorem c807 : PaidIndex 26 807 := by
  have sub : c807bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c807bounds.Sublist Caps67u1.bounds)
  exact c807tree.paid (domain := p67.wheel) (blocks := c807bounds) (fun c h => Caps67u1.sound c (sub h)) 26 807 (by decide +kernel)
def c808bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(256,52)]
def c808tree : CapTree := .leaf
theorem c808 : PaidIndex 26 808 := by
  have sub : c808bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c808bounds.Sublist Caps67u1.bounds)
  exact c808tree.paid (domain := p67.wheel) (blocks := c808bounds) (fun c h => Caps67u1.sound c (sub h)) 26 808 (by decide +kernel)
def c809bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(247,51)]
def c809tree : CapTree := .leaf
theorem c809 : PaidIndex 26 809 := by
  have sub : c809bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c809bounds.Sublist Caps67u1.bounds)
  exact c809tree.paid (domain := p67.wheel) (blocks := c809bounds) (fun c h => Caps67u1.sound c (sub h)) 26 809 (by decide +kernel)
def c810bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(238,48)]
def c810tree : CapTree := .leaf
theorem c810 : PaidIndex 26 810 := by
  have sub : c810bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c810bounds.Sublist Caps67u1.bounds)
  exact c810tree.paid (domain := p67.wheel) (blocks := c810bounds) (fun c h => Caps67u1.sound c (sub h)) 26 810 (by decide +kernel)
def c811bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(230,47)]
def c811tree : CapTree := .leaf
theorem c811 : PaidIndex 26 811 := by
  have sub : c811bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c811bounds.Sublist Caps67u1.bounds)
  exact c811tree.paid (domain := p67.wheel) (blocks := c811bounds) (fun c h => Caps67u1.sound c (sub h)) 26 811 (by decide +kernel)
def c812bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(218,46),(222,47)]
def c812tree : CapTree := .leaf
theorem c812 : PaidIndex 26 812 := by
  have sub : c812bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c812bounds.Sublist Caps67u1.bounds)
  exact c812tree.paid (domain := p67.wheel) (blocks := c812bounds) (fun c h => Caps67u1.sound c (sub h)) 26 812 (by decide +kernel)
def c813bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(214,45)]
def c813tree : CapTree := .leaf
theorem c813 : PaidIndex 26 813 := by
  have sub : c813bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c813bounds.Sublist Caps67u1.bounds)
  exact c813tree.paid (domain := p67.wheel) (blocks := c813bounds) (fun c h => Caps67u1.sound c (sub h)) 26 813 (by decide +kernel)
def c814bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(207,43)]
def c814tree : CapTree := .leaf
theorem c814 : PaidIndex 26 814 := by
  have sub : c814bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c814bounds.Sublist Caps67u1.bounds)
  exact c814tree.paid (domain := p67.wheel) (blocks := c814bounds) (fun c h => Caps67u1.sound c (sub h)) 26 814 (by decide +kernel)
def c815bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(199,42)]
def c815tree : CapTree := .leaf
theorem c815 : PaidIndex 26 815 := by
  have sub : c815bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c815bounds.Sublist Caps67u1.bounds)
  exact c815tree.paid (domain := p67.wheel) (blocks := c815bounds) (fun c h => Caps67u1.sound c (sub h)) 26 815 (by decide +kernel)
def c816bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(192,41)]
def c816tree : CapTree := .leaf
theorem c816 : PaidIndex 26 816 := by
  have sub : c816bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c816bounds.Sublist Caps67u1.bounds)
  exact c816tree.paid (domain := p67.wheel) (blocks := c816bounds) (fun c h => Caps67u1.sound c (sub h)) 26 816 (by decide +kernel)
def c817bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39)]
def c817tree : CapTree := .leaf
theorem c817 : PaidIndex 26 817 := by
  have sub : c817bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c817bounds.Sublist Caps67u1.bounds)
  exact c817tree.paid (domain := p67.wheel) (blocks := c817bounds) (fun c h => Caps67u1.sound c (sub h)) 26 817 (by decide +kernel)
def c818bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(179,38)]
def c818tree : CapTree := .leaf
theorem c818 : PaidIndex 26 818 := by
  have sub : c818bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c818bounds.Sublist Caps67u1.bounds)
  exact c818tree.paid (domain := p67.wheel) (blocks := c818bounds) (fun c h => Caps67u1.sound c (sub h)) 26 818 (by decide +kernel)
def c819bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(173,37)]
def c819tree : CapTree := .leaf
theorem c819 : PaidIndex 26 819 := by
  have sub : c819bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c819bounds.Sublist Caps67u1.bounds)
  exact c819tree.paid (domain := p67.wheel) (blocks := c819bounds) (fun c h => Caps67u1.sound c (sub h)) 26 819 (by decide +kernel)
def c820bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(170,37)]
def c820tree : CapTree := .leaf
theorem c820 : PaidIndex 26 820 := by
  have sub : c820bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c820bounds.Sublist Caps67u1.bounds)
  exact c820tree.paid (domain := p67.wheel) (blocks := c820bounds) (fun c h => Caps67u1.sound c (sub h)) 26 820 (by decide +kernel)
def c821bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(167,36)]
def c821tree : CapTree := .leaf
theorem c821 : PaidIndex 26 821 := by
  have sub : c821bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c821bounds.Sublist Caps67u1.bounds)
  exact c821tree.paid (domain := p67.wheel) (blocks := c821bounds) (fun c h => Caps67u1.sound c (sub h)) 26 821 (by decide +kernel)
def c822bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(158,34),(161,35)]
def c822tree : CapTree := .leaf
theorem c822 : PaidIndex 26 822 := by
  have sub : c822bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c822bounds.Sublist Caps67u1.bounds)
  exact c822tree.paid (domain := p67.wheel) (blocks := c822bounds) (fun c h => Caps67u1.sound c (sub h)) 26 822 (by decide +kernel)
def c823bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(155,33)]
def c823tree : CapTree := .leaf
theorem c823 : PaidIndex 26 823 := by
  have sub : c823bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c823bounds.Sublist Caps67u1.bounds)
  exact c823tree.paid (domain := p67.wheel) (blocks := c823bounds) (fun c h => Caps67u1.sound c (sub h)) 26 823 (by decide +kernel)
def c824bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(150,32)]
def c824tree : CapTree := .leaf
theorem c824 : PaidIndex 26 824 := by
  have sub : c824bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c824bounds.Sublist Caps67u1.bounds)
  exact c824tree.paid (domain := p67.wheel) (blocks := c824bounds) (fun c h => Caps67u1.sound c (sub h)) 26 824 (by decide +kernel)
def c825bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(145,31)]
def c825tree : CapTree := .leaf
theorem c825 : PaidIndex 26 825 := by
  have sub : c825bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c825bounds.Sublist Caps67u1.bounds)
  exact c825tree.paid (domain := p67.wheel) (blocks := c825bounds) (fun c h => Caps67u1.sound c (sub h)) 26 825 (by decide +kernel)
def c826bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(130,28),(139,30)]
def c826tree : CapTree := .leaf
theorem c826 : PaidIndex 26 826 := by
  have sub : c826bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c826bounds.Sublist Caps67u1.bounds)
  exact c826tree.paid (domain := p67.wheel) (blocks := c826bounds) (fun c h => Caps67u1.sound c (sub h)) 26 826 (by decide +kernel)
def c827bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28),(135,29)]
def c827tree : CapTree := .leaf
theorem c827 : PaidIndex 26 827 := by
  have sub : c827bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c827bounds.Sublist Caps67u1.bounds)
  exact c827tree.paid (domain := p67.wheel) (blocks := c827bounds) (fun c h => Caps67u1.sound c (sub h)) 26 827 (by decide +kernel)
def c828bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28)]
def c828tree : CapTree := .leaf
theorem c828 : PaidIndex 26 828 := by
  have sub : c828bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c828bounds.Sublist Caps67u1.bounds)
  exact c828tree.paid (domain := p67.wheel) (blocks := c828bounds) (fun c h => Caps67u1.sound c (sub h)) 26 828 (by decide +kernel)
def c829bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(125,27)]
def c829tree : CapTree := .leaf
theorem c829 : PaidIndex 26 829 := by
  have sub : c829bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c829bounds.Sublist Caps67u1.bounds)
  exact c829tree.paid (domain := p67.wheel) (blocks := c829bounds) (fun c h => Caps67u1.sound c (sub h)) 26 829 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨806, c806⟩,⟨807, c807⟩,⟨808, c808⟩,⟨809, c809⟩,⟨810, c810⟩,⟨811, c811⟩,⟨812, c812⟩,⟨813, c813⟩,⟨814, c814⟩,⟨815, c815⟩,⟨816, c816⟩,⟨817, c817⟩,⟨818, c818⟩,⟨819, c819⟩,⟨820, c820⟩,⟨821, c821⟩,⟨822, c822⟩,⟨823, c823⟩,⟨824, c824⟩,⟨825, c825⟩,⟨826, c826⟩,⟨827, c827⟩,⟨828, c828⟩,⟨829, c829⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow26Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c830bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(120,26),(121,27)]
def c830tree : CapTree := .leaf
theorem c830 : PaidIndex 26 830 := by
  have sub : c830bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c830bounds.Sublist Caps67u1.bounds)
  exact c830tree.paid (domain := p67.wheel) (blocks := c830bounds) (fun c h => Caps67u1.sound c (sub h)) 26 830 (by decide +kernel)
def c831bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(117,26)]
def c831tree : CapTree := .leaf
theorem c831 : PaidIndex 26 831 := by
  have sub : c831bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c831bounds.Sublist Caps67u1.bounds)
  exact c831tree.paid (domain := p67.wheel) (blocks := c831bounds) (fun c h => Caps67u1.sound c (sub h)) 26 831 (by decide +kernel)
def c908bounds : List (ℕ × ℕ) := [(8,3),(9,4)]
def c908tree : CapTree := (.slab (.slab .leaf (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab .leaf (.cut .leaf .leaf)))) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)))
theorem c908 : PaidIndex 26 908 := by
  have sub : c908bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c908bounds.Sublist Caps67u1.bounds)
  exact c908tree.paid (domain := p67.wheel) (blocks := c908bounds) (fun c h => Caps67u1.sound c (sub h)) 26 908 (by decide +kernel)
def c909bounds : List (ℕ × ℕ) := [(8,3),(9,4)]
def c909tree : CapTree := (.slab .leaf (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))))
theorem c909 : PaidIndex 26 909 := by
  have sub : c909bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c909bounds.Sublist Caps67u1.bounds)
  exact c909tree.paid (domain := p67.wheel) (blocks := c909bounds) (fun c h => Caps67u1.sound c (sub h)) 26 909 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 26 j } := [⟨830, c830⟩,⟨831, c831⟩,⟨908, c908⟩,⟨909, c909⟩]
def batch : PaidBatch 26 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 4 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow26Part07

namespace LegendreP2.Proofs.H25.Wheel26
def batch : PaidBatch 26 := LayerRow26.batch |>.merge WheelTables.WheelRow26Part00.batch |>.merge WheelTables.WheelRow26Part01.batch |>.merge WheelTables.WheelRow26Part02.batch |>.merge WheelTables.WheelRow26Part03.batch |>.merge WheelTables.WheelRow26Part04.batch |>.merge WheelTables.WheelRow26Part05.batch |>.merge WheelTables.WheelRow26Part06.batch |>.merge WheelTables.WheelRow26Part07.batch
def slots : List ℕ := [662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 908, 909, 910, 918, 919, 944]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 26 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 176 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel26
