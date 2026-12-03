import Caps73u1
import Caps73u10
import Caps73u4
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow30Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c741bounds : List (ℕ × ℕ) := [(23310,3397),(23710,3455),(24200,3514),(24710,3587),(25230,3660),(25870,3739),(26580,3833),(27300,3939),(28150,4045),(29040,4170),(29410,4218),(29730,4254),(30100,4301),(30110,4303),(30480,4355),(30490,4357),(30900,4409),(31410,4471),(31900,4543),(32500,4615),(33180,4701),(33960,4800),(34850,4913),(35750,5041),(36760,5171),(37920,5319),(38790,5430)]
def c741tree : CapTree := (.slab .leaf .leaf)
theorem c741 : PaidIndex 30 741 := by
  have sub : c741bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps73u10.bounds)
  exact c741tree.paid (domain := p73.wheel) (blocks := c741bounds) (fun c h => Caps73u10.sound c (sub h)) 30 741 (by decide +kernel)
def c742bounds : List (ℕ × ℕ) := [(22290,3264),(22660,3310),(23060,3365),(23530,3424),(24010,3495),(24550,3566),(25130,3646),(25780,3733),(26550,3828),(27330,3942),(28150,4045),(28260,4059),(28400,4081),(28650,4117),(28920,4152),(29170,4181),(29260,4194),(29620,4243),(30040,4295),(30480,4355),(30990,4419),(31540,4493),(32160,4573),(32830,4662),(33640,4761),(34560,4877),(35540,5012),(36630,5154),(37070,5208)]
def c742tree : CapTree := (.slab .leaf .leaf)
theorem c742 : PaidIndex 30 742 := by
  have sub : c742bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps73u10.bounds)
  exact c742tree.paid (domain := p73.wheel) (blocks := c742bounds) (fun c h => Caps73u10.sound c (sub h)) 30 742 (by decide +kernel)
def c743bounds : List (ℕ × ℕ) := [(21790,3198),(22110,3240),(22420,3287),(22820,3333),(23280,3393),(23760,3462),(24290,3533),(24890,3611),(25550,3700),(26320,3799),(27140,3913),(27480,3960),(27670,3988),(27900,4015),(28170,4049),(28450,4090),(28760,4130),(29080,4175),(29450,4222),(29860,4275),(30310,4334),(30850,4400),(31470,4479),(32130,4569),(32890,4664),(33740,4773),(34690,4897),(35430,4998)]
def c743tree : CapTree := (.slab .leaf .leaf)
theorem c743 : PaidIndex 30 743 := by
  have sub : c743bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps73u10.bounds)
  exact c743tree.paid (domain := p73.wheel) (blocks := c743bounds) (fun c h => Caps73u10.sound c (sub h)) 30 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(21350,3133),(21660,3177),(21990,3223),(22360,3274),(22800,3329),(23280,3393),(23770,3465),(24340,3538),(24930,3622),(25590,3709),(26420,3810),(26880,3876),(27100,3906),(27270,3933),(27280,3937),(27290,3939),(27500,3964),(27750,3996),(28020,4032),(28350,4071),(28670,4120),(29020,4167),(29400,4217),(29850,4272),(30330,4338),(30890,4407),(31510,4489),(32220,4579),(33000,4681),(33940,4796),(34640,4889)]
def c744tree : CapTree := (.slab .leaf .leaf)
theorem c744 : PaidIndex 30 744 := by
  have sub : c744bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps73u10.bounds)
  exact c744tree.paid (domain := p73.wheel) (blocks := c744bounds) (fun c h => Caps73u10.sound c (sub h)) 30 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(20350,3003),(20590,3033),(20840,3068),(21190,3106),(21520,3158),(21880,3208),(22270,3261),(22710,3319),(23180,3384),(23710,3455),(24290,3533),(24920,3620),(25630,3715),(25760,3729),(25910,3749),(26060,3770),(26250,3792),(26470,3820),(26700,3846),(26730,3852),(26970,3888),(27220,3925),(27480,3960),(27770,3999),(28100,4040),(28440,4087),(28810,4138),(29250,4192),(29750,4256),(30280,4329),(30880,4406),(31540,4493),(32300,4589),(33130,4699),(33860,4784)]
def c745tree : CapTree := (.slab .leaf .leaf)
theorem c745 : PaidIndex 30 745 := by
  have sub : c745bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps73u10.bounds)
  exact c745tree.paid (domain := p73.wheel) (blocks := c745bounds) (fun c h => Caps73u10.sound c (sub h)) 30 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(19510,2883),(19720,2914),(19950,2946),(20200,2980),(20460,3018),(20790,3056),(21190,3106),(21560,3165),(21980,3221),(22410,3284),(22900,3348),(23500,3420),(24150,3510),(24530,3562),(24660,3578),(24760,3597),(24870,3606),(24890,3611),(24970,3629),(25110,3642),(25230,3660),(25350,3679),(25500,3696),(25540,3698),(25680,3718),(25890,3743),(26100,3776),(26370,3807),(26700,3846),(27000,3894),(27280,3937),(27620,3978),(28000,4028),(28420,4083),(28830,4143),(29320,4204),(29860,4275),(30480,4355),(31210,4445),(32030,4552),(32360,4600)]
def c746tree : CapTree := (.slab .leaf .leaf)
theorem c746 : PaidIndex 30 746 := by
  have sub : c746bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps73u10.bounds)
  exact c746tree.paid (domain := p73.wheel) (blocks := c746bounds) (fun c h => Caps73u10.sound c (sub h)) 30 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(18650,2768),(18780,2790),(18970,2812),(19170,2840),(19410,2870),(19650,2905),(19920,2942),(20210,2982),(20520,3025),(20860,3072),(21290,3123),(21710,3187),(22180,3250),(22710,3319),(23310,3397),(23430,3415),(23530,3424),(23600,3438),(23680,3448),(23750,3461),(23820,3469),(23890,3481),(23980,3489),(24000,3492),(24120,3507),(24240,3523),(24390,3541),(24440,3550),(24540,3564),(24710,3587),(24890,3611),(25050,3638),(25230,3660),(25430,3688),(25670,3717),(25920,3751),(26190,3788),(26550,3828),(26890,3880),(27240,3929),(27630,3980),(28090,4038),(28580,4106),(29090,4176),(29720,4252),(30400,4344),(30930,4415)]
def c747tree : CapTree := (.slab .leaf .leaf)
theorem c747 : PaidIndex 30 747 := by
  have sub : c747bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps73u10.bounds)
  exact c747tree.paid (domain := p73.wheel) (blocks := c747bounds) (fun c h => Caps73u10.sound c (sub h)) 30 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(17780,2652),(17870,2664),(17960,2676),(18070,2691),(18160,2707),(18290,2721),(18430,2739),(18570,2759),(18740,2782),(18950,2807),(19160,2838),(19410,2870),(19660,2907),(19950,2946),(20260,2989),(20600,3035),(21000,3086),(21430,3146),(21890,3210),(22390,3280),(22660,3310),(22920,3352),(22970,3355),(23280,3393),(23380,3408),(23670,3446),(24090,3503),(24550,3566),(25030,3634),(25320,3676),(25560,3703),(25570,3705),(25870,3739),(26150,3783),(26160,3785),(26290,3795),(26500,3824),(26880,3876),(27260,3932),(27660,3986),(28150,4045),(28650,4117),(29220,4190),(29560,4239)]
def c748tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c748 : PaidIndex 30 748 := by
  have sub : c748bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps73u10.bounds)
  exact c748tree.paid (domain := p73.wheel) (blocks := c748bounds) (fun c h => Caps73u10.sound c (sub h)) 30 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(16980,2545),(17010,2549),(17050,2553),(17080,2559),(17130,2563),(17190,2570),(17270,2581),(17370,2593),(17460,2606),(17570,2620),(17700,2638),(17810,2657),(17920,2674),(18070,2691),(18210,2713),(18380,2733),(18570,2759),(18760,2786),(19000,2817),(19260,2852),(19570,2891),(19900,2938),(20250,2986),(20620,3040),(21040,3095),(21520,3158),(21600,3172),(21860,3204),(22050,3231),(22140,3243),(22370,3275),(22410,3284),(22730,3324),(23100,3371),(23540,3426),(24000,3492),(24230,3521),(24440,3550),(24520,3560),(24670,3582),(24900,3614),(25040,3636),(25140,3649),(25410,3685),(25700,3724),(26020,3765),(26440,3814),(26870,3875),(27280,3937),(27770,3999),(28250,4057)]
def c749tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c749 : PaidIndex 30 749 := by
  have sub : c749bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps73u10.bounds)
  exact c749tree.paid (domain := p73.wheel) (blocks := c749bounds) (fun c h => Caps73u10.sound c (sub h)) 30 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(16648,2444),(17100,2505),(17640,2573),(18228,2654),(18880,2743),(19596,2841),(20376,2948),(20844,3007),(21292,3062),(21324,3066),(21396,3078),(21780,3128),(22312,3199),(22896,3278),(23580,3363),(24360,3464),(25200,3579),(26128,3702),(26992,3818)]
def c750tree : CapTree := (.slab .leaf .leaf)
theorem c750 : PaidIndex 30 750 := by
  have sub : c750bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps73u4.bounds)
  exact c750tree.paid (domain := p73.wheel) (blocks := c750bounds) (fun c h => Caps73u4.sound c (sub h)) 30 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(15936,2350),(16392,2407),(16888,2476),(17460,2551),(18112,2637),(18848,2736),(19640,2847),(19940,2888),(20316,2940),(20472,2958),(20796,2996),(21328,3067),(21908,3145),(22528,3231),(23244,3322),(24064,3428),(24992,3549),(25796,3661)]
def c751tree : CapTree := (.slab .leaf .leaf)
theorem c751 : PaidIndex 30 751 := by
  have sub : c751bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps73u4.bounds)
  exact c751tree.paid (domain := p73.wheel) (blocks := c751bounds) (fun c h => Caps73u4.sound c (sub h)) 30 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(15216,2251),(15580,2299),(15984,2354),(16444,2416),(16952,2485),(17532,2562),(18192,2650),(18920,2749),(19008,2763),(19348,2804),(19584,2840),(19696,2854),(20092,2906),(20508,2964),(21004,3026),(21536,3099),(22144,3177),(22808,3267),(23588,3365),(24504,3480),(24652,3503)]
def c752tree : CapTree := (.slab .leaf .leaf)
theorem c752 : PaidIndex 30 752 := by
  have sub : c752bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps73u4.bounds)
  exact c752tree.paid (domain := p73.wheel) (blocks := c752bounds) (fun c h => Caps73u4.sound c (sub h)) 30 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(14580,2165),(14916,2211),(15316,2263),(15772,2324),(16264,2393),(16840,2468),(17496,2555),(18240,2655),(18592,2702),(18736,2720),(18944,2754),(19356,2806),(19812,2867),(20292,2935),(20840,3006),(21464,3087),(22164,3179),(22920,3283),(23560,3361)]
def c753tree : CapTree := (.slab .leaf .leaf)
theorem c753 : PaidIndex 30 753 := by
  have sub : c753bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps73u4.bounds)
  exact c753tree.paid (domain := p73.wheel) (blocks := c753bounds) (fun c h => Caps73u4.sound c (sub h)) 30 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(13980,2079),(14336,2127),(14704,2181),(15096,2237),(15576,2297),(16104,2370),(16684,2450),(17368,2538),(17436,2547),(17732,2590),(17924,2614),(18100,2634),(18504,2688),(18908,2748),(19372,2808),(19884,2877),(20416,2953),(21064,3032),(21780,3128),(22516,3228)]
def c754tree : CapTree := (.slab .leaf .leaf)
theorem c754 : PaidIndex 30 754 := by
  have sub : c754bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps73u4.bounds)
  exact c754tree.paid (domain := p73.wheel) (blocks := c754bounds) (fun c h => Caps73u4.sound c (sub h)) 30 754 (by decide +kernel)
def c755bounds : List (ℕ × ℕ) := [(13368,1997),(13684,2038),(14032,2088),(14428,2141),(14852,2201),(15332,2266),(15876,2339),(16500,2422),(16632,2442),(16892,2477),(17148,2510),(17212,2516),(17568,2564),(17964,2617),(18424,2676),(18884,2744),(19408,2813),(19956,2891),(20580,2972),(21304,3065),(21520,3098)]
def c755tree : CapTree := (.slab .leaf .leaf)
theorem c755 : PaidIndex 30 755 := by
  have sub : c755bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps73u4.bounds)
  exact c755tree.paid (domain := p73.wheel) (blocks := c755bounds) (fun c h => Caps73u4.sound c (sub h)) 30 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(12780,1915),(13044,1952),(13352,1993),(13684,2038),(14052,2090),(14460,2146),(14896,2209),(15420,2276),(15884,2341),(16000,2356),(16092,2369),(16328,2400),(16408,2409),(16596,2435),(16884,2475),(17232,2518),(17600,2570),(18024,2625),(18504,2688),(18984,2759),(19504,2831),(20108,2909),(20564,2971)]
def c756tree : CapTree := (.slab .leaf .leaf)
theorem c756 : PaidIndex 30 756 := by
  have sub : c756bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps73u4.bounds)
  exact c756tree.paid (domain := p73.wheel) (blocks := c756bounds) (fun c h => Caps73u4.sound c (sub h)) 30 756 (by decide +kernel)
def c757bounds : List (ℕ × ℕ) := [(12264,1841),(12516,1880),(12816,1919),(13148,1965),(13516,2016),(13948,2073),(14420,2139),(14916,2211),(15204,2248),(15420,2276),(15488,2287),(15672,2308),(15696,2313),(15920,2346),(16200,2382),(16516,2425),(16868,2472),(17276,2525),(17708,2586),(18208,2651),(18788,2726),(19408,2813),(19656,2850)]
def c757tree : CapTree := (.slab .leaf .leaf)
theorem c757 : PaidIndex 30 757 := by
  have sub : c757bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps73u4.bounds)
  exact c757tree.paid (domain := p73.wheel) (blocks := c757bounds) (fun c h => Caps73u4.sound c (sub h)) 30 757 (by decide +kernel)
def c758bounds : List (ℕ × ℕ) := [(11724,1771),(12000,1806),(12300,1848),(12620,1894),(12992,1944),(13400,2001),(13872,2064),(14404,2137),(14544,2160),(14748,2187),(14948,2218),(14980,2219),(15020,2227),(15204,2248),(15484,2286),(15792,2328),(16148,2375),(16544,2428),(16968,2487),(17460,2551),(18024,2625),(18640,2709),(18784,2725)]
def c758tree : CapTree := (.slab .leaf .leaf)
theorem c758 : PaidIndex 30 758 := by
  have sub : c758bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps73u4.bounds)
  exact c758tree.paid (domain := p73.wheel) (blocks := c758bounds) (fun c h => Caps73u4.sound c (sub h)) 30 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(11464,1736),(11708,1768),(12000,1806),(12324,1850),(12676,1901),(13080,1955),(13540,2018),(14032,2088),(14248,2116),(14368,2132),(14448,2145),(14676,2175),(14908,2210),(15168,2244),(15464,2284),(15796,2329),(16176,2378),(16600,2436),(17072,2500),(17620,2571),(17952,2617)]
def c759tree : CapTree := (.slab .leaf .leaf)
theorem c759 : PaidIndex 30 759 := by
  have sub : c759bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps73u4.bounds)
  exact c759tree.paid (domain := p73.wheel) (blocks := c759bounds) (fun c h => Caps73u4.sound c (sub h)) 30 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(11204,1699),(11424,1728),(11676,1762),(11944,1801),(12268,1842),(12612,1892),(13004,1945),(13440,2005),(13920,2070),(13948,2073),(14056,2091),(14100,2096),(14312,2123),(14508,2154),(14736,2185),(14980,2219),(15264,2256),(15576,2297),(15900,2345),(16268,2394),(16684,2450),(17188,2512),(17548,2563)]
def c760tree : CapTree := (.slab .leaf .leaf)
theorem c760 : PaidIndex 30 760 := by
  have sub : c760bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps73u4.bounds)
  exact c760tree.paid (domain := p73.wheel) (blocks := c760bounds) (fun c h => Caps73u4.sound c (sub h)) 30 760 (by decide +kernel)
def c761bounds : List (ℕ × ℕ) := [(10748,1633),(10968,1664),(11200,1698),(11456,1734),(11732,1773),(12076,1816),(12452,1869),(12888,1928),(13320,1987),(13360,1995),(13492,2013),(13684,2038),(13748,2049),(13900,2068),(14128,2101),(14388,2135),(14672,2174),(14944,2217),(15272,2258),(15672,2308),(16084,2368),(16560,2431),(17084,2503),(17156,2511)]
def c761tree : CapTree := (.slab .leaf .leaf)
theorem c761 : PaidIndex 30 761 := by
  have sub : c761bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps73u4.bounds)
  exact c761tree.paid (domain := p73.wheel) (blocks := c761bounds) (fun c h => Caps73u4.sound c (sub h)) 30 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(10304,1569),(10532,1601),(10768,1636),(11044,1673),(11328,1715),(11640,1759),(12020,1808),(12436,1867),(12740,1907),(12912,1932),(13092,1958),(13152,1966),(13308,1985),(13540,2018),(13788,2053),(14068,2091),(14376,2133),(14700,2179),(15040,2229),(15456,2281),(15896,2344),(16396,2408)]
def c762tree : CapTree := (.slab .leaf .leaf)
theorem c762 : PaidIndex 30 762 := by
  have sub : c762bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps73u4.bounds)
  exact c762tree.paid (domain := p73.wheel) (blocks := c762bounds) (fun c h => Caps73u4.sound c (sub h)) 30 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(9888,1509),(10092,1543),(10352,1575),(10632,1615),(10928,1659),(11256,1705),(11616,1756),(12056,1813),(12208,1833),(12368,1860),(12516,1880),(12544,1884),(12584,1889),(12752,1911),(12980,1943),(13216,1977),(13492,2013),(13808,2055),(14168,2103),(14536,2158),(14928,2214),(15400,2274),(15668,2308)]
def c763tree : CapTree := (.slab .leaf .leaf)
theorem c763 : PaidIndex 30 763 := by
  have sub : c763bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps73u4.bounds)
  exact c763tree.paid (domain := p73.wheel) (blocks := c763bounds) (fun c h => Caps73u4.sound c (sub h)) 30 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(9452,1453),(9692,1482),(9952,1519),(10228,1560),(10548,1602),(10892,1654),(11268,1708),(11676,1762),(11704,1767),(11844,1787),(12040,1809),(12056,1813),(12292,1845),(12516,1880),(12804,1916),(13112,1960),(13452,2007),(13836,2059),(14260,2118),(14708,2182),(14976,2219)]
def c764tree : CapTree := (.slab .leaf .leaf)
theorem c764 : PaidIndex 30 764 := by
  have sub : c764bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps73u4.bounds)
  exact c764tree.paid (domain := p73.wheel) (blocks := c764bounds) (fun c h => Caps73u4.sound c (sub h)) 30 764 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 30 j } := [⟨741, c741⟩,⟨742, c742⟩,⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩,⟨755, c755⟩,⟨756, c756⟩,⟨757, c757⟩,⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩,⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩]
def batch : PaidBatch 30 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow30Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow30Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c765bounds : List (ℕ × ℕ) := [(9000,1392),(9156,1412),(9332,1437),(9548,1465),(9796,1499),(10056,1536),(10368,1578),(10716,1627),(11088,1682),(11120,1688),(11244,1704),(11380,1723),(11508,1740),(11516,1742),(11536,1744),(11708,1768),(11920,1794),(12124,1826),(12360,1858),(12620,1894),(12936,1934),(13288,1982),(13668,2036),(14080,2094),(14312,2123)]
def c765tree : CapTree := (.slab .leaf .leaf)
theorem c765 : PaidIndex 30 765 := by
  have sub : c765bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps73u4.bounds)
  exact c765tree.paid (domain := p73.wheel) (blocks := c765bounds) (fun c h => Caps73u4.sound c (sub h)) 30 765 (by decide +kernel)
def c766bounds : List (ℕ × ℕ) := [(8688,1341),(8872,1371),(9072,1400),(9288,1430),(9548,1465),(9852,1506),(10176,1554),(10572,1605),(10692,1623),(10840,1647),(10996,1668),(11000,1669),(11020,1671),(11172,1694),(11372,1721),(11580,1750),(11812,1783),(12088,1819),(12396,1862),(12744,1909),(13132,1963),(13584,2023),(13676,2037)]
def c766tree : CapTree := (.slab .leaf .leaf)
theorem c766 : PaidIndex 30 766 := by
  have sub : c766bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps73u4.bounds)
  exact c766tree.paid (domain := p73.wheel) (blocks := c766bounds) (fun c h => Caps73u4.sound c (sub h)) 30 766 (by decide +kernel)
def c767bounds : List (ℕ × ℕ) := [(8288,1288),(8472,1311),(8688,1341),(8908,1375),(9140,1410),(9408,1446),(9736,1489),(10080,1540),(10216,1558),(10368,1578),(10476,1595),(10540,1602),(10548,1602),(10720,1629),(10900,1656),(11100,1684),(11328,1715),(11580,1750),(11860,1789),(12200,1832),(12560,1885),(12956,1940),(13072,1954)]
def c767tree : CapTree := (.slab .leaf .leaf)
theorem c767 : PaidIndex 30 767 := by
  have sub : c767bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps73u4.bounds)
  exact c767tree.paid (domain := p73.wheel) (blocks := c767bounds) (fun c h => Caps73u4.sound c (sub h)) 30 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(7956,1238),(8116,1263),(8300,1289),(8512,1318),(8748,1351),(8984,1389),(9260,1426),(9588,1470),(9768,1494),(9920,1514),(9960,1521),(10064,1538),(10084,1542),(10228,1560),(10420,1585),(10632,1615),(10844,1648),(11084,1681),(11356,1718),(11640,1759),(11980,1804),(12356,1857),(12492,1876)]
def c768tree : CapTree := (.slab .leaf .leaf)
theorem c768 : PaidIndex 30 768 := by
  have sub : c768bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps73u4.bounds)
  exact c768tree.paid (domain := p73.wheel) (blocks := c768bounds) (fun c h => Caps73u4.sound c (sub h)) 30 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(7600,1186),(7728,1207),(7880,1227),(8040,1251),(8208,1277),(8404,1304),(8640,1335),(8896,1372),(9160,1413),(9288,1430),(9352,1440),(9432,1450),(9464,1455),(9524,1462),(9640,1477),(9648,1479),(9768,1494),(9932,1515),(10080,1540),(10248,1563),(10440,1589),(10672,1619),(10896,1655),(11136,1690),(11416,1727),(11720,1770),(11940,1799)]
def c769tree : CapTree := (.slab .leaf .leaf)
theorem c769 : PaidIndex 30 769 := by
  have sub : c769bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps73u4.bounds)
  exact c769tree.paid (domain := p73.wheel) (blocks := c769bounds) (fun c h => Caps73u4.sound c (sub h)) 30 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(7256,1141),(7348,1157),(7492,1172),(7656,1195),(7840,1221),(8040,1251),(8248,1283),(8496,1316),(8764,1355),(8908,1375),(8976,1387),(9060,1397),(9144,1411),(9232,1421),(9248,1424),(9352,1440),(9480,1456),(9636,1476),(9812,1501),(9984,1528),(10176,1554),(10420,1585),(10692,1623),(10972,1665),(11272,1709),(11408,1726)]
def c770tree : CapTree := (.slab .leaf .leaf)
theorem c770 : PaidIndex 30 770 := by
  have sub : c770bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps73u4.bounds)
  exact c770tree.paid (domain := p73.wheel) (blocks := c770bounds) (fun c h => Caps73u4.sound c (sub h)) 30 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(6976,1099),(7104,1119),(7240,1140),(7392,1161),(7600,1186),(7836,1220),(8076,1257),(8340,1296),(8540,1323),(8668,1338),(8800,1358),(8832,1364),(8932,1379),(9064,1399),(9224,1420),(9404,1445),(9604,1473),(9848,1505),(10092,1543),(10380,1581),(10712,1626),(10904,1657)]
def c771tree : CapTree := (.slab .leaf .leaf)
theorem c771 : PaidIndex 30 771 := by
  have sub : c771bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps73u4.bounds)
  exact c771tree.paid (domain := p73.wheel) (blocks := c771bounds) (fun c h => Caps73u4.sound c (sub h)) 30 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(6668,1055),(6788,1072),(6928,1092),(7076,1114),(7232,1138),(7404,1163),(7628,1191),(7880,1227),(8140,1267),(8152,1269),(8232,1280),(8324,1292),(8416,1307),(8448,1309),(8452,1310),(8532,1321),(8672,1339),(8820,1360),(8964,1384),(9124,1407),(9300,1432),(9508,1460),(9756,1492),(10012,1532),(10328,1572),(10420,1585)]
def c772tree : CapTree := (.slab .leaf .leaf)
theorem c772 : PaidIndex 30 772 := by
  have sub : c772bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps73u4.bounds)
  exact c772tree.paid (domain := p73.wheel) (blocks := c772bounds) (fun c h => Caps73u4.sound c (sub h)) 30 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(6400,1014),(6520,1033),(6644,1052),(6792,1073),(6948,1096),(7116,1122),(7308,1149),(7532,1180),(7800,1215),(7832,1219),(7924,1234),(8024,1249),(8080,1259),(8084,1261),(8124,1265),(8232,1280),(8344,1297),(8492,1315),(8668,1338),(8852,1366),(9032,1395),(9244,1423),(9484,1457),(9768,1494),(9960,1521)]
def c773tree : CapTree := (.slab .leaf .leaf)
theorem c773 : PaidIndex 30 773 := by
  have sub : c773bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps73u4.bounds)
  exact c773tree.paid (domain := p73.wheel) (blocks := c773bounds) (fun c h => Caps73u4.sound c (sub h)) 30 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(6100,972),(6192,985),(6292,1000),(6412,1016),(6552,1036),(6688,1058),(6852,1080),(7024,1107),(7204,1135),(7412,1164),(7460,1167),(7512,1176),(7596,1185),(7668,1197),(7672,1198),(7736,1209),(7772,1210),(7872,1226),(7972,1241),(8076,1257),(8192,1274),(8324,1292),(8480,1313),(8664,1337),(8852,1366),(9036,1396),(9256,1425),(9508,1460),(9520,1461)]
def c774tree : CapTree := (.slab .leaf .leaf)
theorem c774 : PaidIndex 30 774 := by
  have sub : c774bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps73u4.bounds)
  exact c774tree.paid (domain := p73.wheel) (blocks := c774bounds) (fun c h => Caps73u4.sound c (sub h)) 30 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(6008,957),(6128,976),(6272,996),(6424,1019),(6584,1044),(6780,1070),(6988,1102),(7204,1135),(7300,1148),(7352,1158),(7400,1163),(7428,1166),(7516,1177),(7636,1192),(7776,1211),(7920,1232),(8072,1256),(8232,1280),(8412,1306),(8628,1334),(8864,1369),(9096,1405)]
def c775tree : CapTree := (.slab .leaf .leaf)
theorem c775 : PaidIndex 30 775 := by
  have sub : c775bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps73u4.bounds)
  exact c775tree.paid (domain := p73.wheel) (blocks := c775bounds) (fun c h => Caps73u4.sound c (sub h)) 30 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(5868,937),(5996,954),(6120,975),(6268,995),(6424,1019),(6588,1045),(6780,1070),(6996,1103),(7132,1124),(7192,1132),(7232,1138),(7240,1140),(7260,1142),(7324,1153),(7404,1163),(7512,1176),(7648,1193),(7788,1214),(7948,1237),(8104,1262),(8272,1287),(8480,1313),(8724,1347),(8892,1372)]
def c776tree : CapTree := (.slab .leaf .leaf)
theorem c776 : PaidIndex 30 776 := by
  have sub : c776bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps73u4.bounds)
  exact c776tree.paid (domain := p73.wheel) (blocks := c776bounds) (fun c h => Caps73u4.sound c (sub h)) 30 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(5616,901),(5740,917),(5868,937),(6012,958),(6164,981),(6336,1006),(6540,1034),(6760,1068),(6844,1079),(6916,1091),(6988,1102),(7004,1104),(7076,1114),(7080,1115),(7156,1128),(7240,1140),(7332,1154),(7468,1169),(7620,1189),(7788,1214),(7972,1241),(8176,1271),(8400,1302),(8672,1339),(8692,1342)]
def c777tree : CapTree := (.slab .leaf .leaf)
theorem c777 : PaidIndex 30 777 := by
  have sub : c777bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps73u4.bounds)
  exact c777tree.paid (domain := p73.wheel) (blocks := c777bounds) (fun c h => Caps73u4.sound c (sub h)) 30 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(5368,867),(5448,880),(5556,893),(5708,911),(5860,936),(6024,960),(6208,987),(6420,1018),(6556,1037),(6628,1049),(6644,1052),(6724,1061),(6772,1069),(6812,1076),(6908,1090),(7008,1105),(7112,1121),(7232,1138),(7348,1157),(7512,1176),(7704,1202),(7920,1232),(8140,1267),(8308,1291)]
def c778tree : CapTree := (.slab .leaf .leaf)
theorem c778 : PaidIndex 30 778 := by
  have sub : c778bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps73u4.bounds)
  exact c778tree.paid (domain := p73.wheel) (blocks := c778bounds) (fun c h => Caps73u4.sound c (sub h)) 30 778 (by decide +kernel)
def c779bounds : List (ℕ × ℕ) := [(5156,833),(5256,848),(5364,865),(5484,883),(5640,903),(5812,928),(6008,957),(6220,989),(6272,996),(6352,1008),(6440,1021),(6468,1024),(6480,1026),(6540,1034),(6640,1051),(6752,1067),(6876,1084),(7008,1105),(7148,1126),(7308,1149),(7500,1173),(7716,1205),(7940,1235)]
def c779tree : CapTree := (.slab .leaf .leaf)
theorem c779 : PaidIndex 30 779 := by
  have sub : c779bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps73u4.bounds)
  exact c779tree.paid (domain := p73.wheel) (blocks := c779bounds) (fun c h => Caps73u4.sound c (sub h)) 30 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(4932,801),(5016,815),(5124,828),(5236,846),(5364,865),(5496,886),(5676,908),(5880,938),(6004,956),(6060,967),(6096,970),(6136,977),(6200,986),(6220,989),(6312,1003),(6420,1018),(6540,1034),(6668,1055),(6808,1075),(6972,1098),(7132,1124),(7312,1150),(7528,1179),(7588,1184)]
def c780tree : CapTree := (.slab .leaf .leaf)
theorem c780 : PaidIndex 30 780 := by
  have sub : c780bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps73u4.bounds)
  exact c780tree.paid (domain := p73.wheel) (blocks := c780bounds) (fun c h => Caps73u4.sound c (sub h)) 30 780 (by decide +kernel)
def c781bounds : List (ℕ × ℕ) := [(4732,770),(4828,785),(4928,800),(5024,817),(5156,833),(5284,855),(5420,876),(5608,899),(5748,918),(5824,930),(5916,943),(5932,945),(6012,958),(6104,973),(6216,988),(6336,1006),(6480,1026),(6628,1049),(6792,1073),(6976,1099),(7168,1129),(7252,1141)]
def c781tree : CapTree := (.slab .leaf .leaf)
theorem c781 : PaidIndex 30 781 := by
  have sub : c781bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps73u4.bounds)
  exact c781tree.paid (domain := p73.wheel) (blocks := c781bounds) (fun c h => Caps73u4.sound c (sub h)) 30 781 (by decide +kernel)
def c782bounds : List (ℕ × ℕ) := [(4566,738),(4690,757),(4806,777),(4956,797),(5126,822),(5310,850),(5534,878),(5546,880),(5664,896),(5674,898),(5790,917),(5944,937),(6098,962),(6282,987),(6480,1017),(6696,1049),(6929,1084)]
def c782tree : CapTree := (.slab .leaf .leaf)
theorem c782 : PaidIndex 30 782 := by
  have sub : c782bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps73u1.bounds)
  exact c782tree.paid (domain := p73.wheel) (blocks := c782bounds) (fun c h => Caps73u1.sound c (sub h)) 30 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(4374,709),(4494,728),(4636,748),(4776,771),(4946,795),(5130,823),(5280,844),(5344,854),(5364,857),(5428,867),(5466,871),(5612,888),(5756,912),(5912,935),(6092,960),(6308,990),(6534,1025),(6622,1038)]
def c783tree : CapTree := (.slab .leaf .leaf)
theorem c783 : PaidIndex 30 783 := by
  have sub : c783bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps73u1.bounds)
  exact c783tree.paid (domain := p73.wheel) (blocks := c783bounds) (fun c h => Caps73u1.sound c (sub h)) 30 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(4200,682),(4334,702),(4452,724),(4622,744),(4780,772),(4960,799),(5040,810),(5126,822),(5180,829),(5193,834),(5228,836),(5328,853),(5450,869),(5616,889),(5768,916),(5964,941),(6188,973),(6329,993)]
def c784tree : CapTree := (.slab .leaf .leaf)
theorem c784 : PaidIndex 30 784 := by
  have sub : c784bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps73u1.bounds)
  exact c784tree.paid (domain := p73.wheel) (blocks := c784bounds) (fun c h => Caps73u1.sound c (sub h)) 30 784 (by decide +kernel)
def c785bounds : List (ℕ × ℕ) := [(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4908,791),(5012,807),(5136,824),(5282,845),(5450,869),(5664,896),(5888,932),(6049,954)]
def c785tree : CapTree := .leaf
theorem c785 : PaidIndex 30 785 := by
  have sub : c785bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps73u1.bounds)
  exact c785tree.paid (domain := p73.wheel) (blocks := c785bounds) (fun c h => Caps73u1.sound c (sub h)) 30 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(3752,616),(3780,618),(3792,622),(3804,624),(3820,626),(3842,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5781,917)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 30 786 := by
  have sub : c786bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps73u1.bounds)
  exact c786tree.paid (domain := p73.wheel) (blocks := c786bounds) (fun c h => Caps73u1.sound c (sub h)) 30 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(3674,605),(3786,620),(3916,639),(4040,661),(4200,682),(4374,709),(4427,717),(4496,729),(4548,736),(4584,741),(4670,755),(4754,769),(4860,783),(4974,801),(5112,819),(5266,842),(5446,868),(5524,877)]
def c787tree : CapTree := (.slab .leaf .leaf)
theorem c787 : PaidIndex 30 787 := by
  have sub : c787bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps73u1.bounds)
  exact c787tree.paid (domain := p73.wheel) (blocks := c787bounds) (fun c h => Caps73u1.sound c (sub h)) 30 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(3520,582),(3630,597),(3750,615),(3894,635),(4036,660),(4206,684),(4242,689),(4334,702),(4351,706),(4427,717),(4512,733),(4632,747),(4742,767),(4878,785),(5012,807),(5184,830),(5280,844)]
def c788tree : CapTree := (.slab .leaf .leaf)
theorem c788 : PaidIndex 30 788 := by
  have sub : c788bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps73u1.bounds)
  exact c788tree.paid (domain := p73.wheel) (blocks := c788bounds) (fun c h => Caps73u1.sound c (sub h)) 30 788 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 30 j } := [⟨765, c765⟩,⟨766, c766⟩,⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩,⟨779, c779⟩,⟨780, c780⟩,⟨781, c781⟩,⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩,⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩]
def batch : PaidBatch 30 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow30Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow30Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c789bounds : List (ℕ × ℕ) := [(3360,560),(3446,572),(3552,587),(3674,605),(3820,626),(3976,651),(4044,662),(4112,672),(4160,677),(4163,678),(4206,684),(4314,699),(4427,717),(4548,736),(4686,756),(4822,779),(4980,802),(5046,812)]
def c789tree : CapTree := (.slab .leaf .leaf)
theorem c789 : PaidIndex 30 789 := by
  have sub : c789bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps73u1.bounds)
  exact c789tree.paid (domain := p73.wheel) (blocks := c789bounds) (fun c h => Caps73u1.sound c (sub h)) 30 789 (by decide +kernel)
def c790bounds : List (ℕ × ℕ) := [(3236,539),(3334,553),(3438,570),(3558,588),(3700,608),(3882,633),(3894,635),(3972,649),(3982,652),(4052,663),(4160,677),(4298,695),(4427,717),(4570,739),(4720,763),(4822,779)]
def c790tree : CapTree := (.slab .leaf .leaf)
theorem c790 : PaidIndex 30 790 := by
  have sub : c790bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps73u1.bounds)
  exact c790tree.paid (domain := p73.wheel) (blocks := c790bounds) (fun c h => Caps73u1.sound c (sub h)) 30 790 (by decide +kernel)
def c791bounds : List (ℕ × ℕ) := [(3156,527),(3240,540),(3336,554),(3444,571),(3566,589),(3710,610),(3792,622),(3810,625),(3882,633),(3970,648),(4052,663),(4160,677),(4298,695),(4427,717),(4570,739),(4608,743)]
def c791tree : CapTree := (.slab .leaf .leaf)
theorem c791 : PaidIndex 30 791 := by
  have sub : c791bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps73u1.bounds)
  exact c791tree.paid (domain := p73.wheel) (blocks := c791bounds) (fun c h => Caps73u1.sound c (sub h)) 30 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(3110,517),(3186,533),(3282,546),(3376,562),(3510,578),(3656,601),(3704,609),(3727,613),(3782,619),(3878,632),(3970,648),(4060,664),(4170,679),(4308,697),(4436,720),(4505,732)]
def c792tree : CapTree := (.slab .leaf .leaf)
theorem c792 : PaidIndex 30 792 := by
  have sub : c792bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps73u1.bounds)
  exact c792tree.paid (domain := p73.wheel) (blocks := c792bounds) (fun c h => Caps73u1.sound c (sub h)) 30 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(2906,485),(2928,488),(2948,492),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4404,715)]
def c793tree : CapTree := .leaf
theorem c793 : PaidIndex 30 793 := by
  have sub : c793bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps73u1.bounds)
  exact c793tree.paid (domain := p73.wheel) (blocks := c793bounds) (fun c h => Caps73u1.sound c (sub h)) 30 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(2772,466),(2774,467),(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3766,617),(3894,635),(4020,657),(4164,678),(4209,686)]
def c794tree : CapTree := .leaf
theorem c794 : PaidIndex 30 794 := by
  have sub : c794bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps73u1.bounds)
  exact c794tree.paid (domain := p73.wheel) (blocks := c794bounds) (fun c h => Caps73u1.sound c (sub h)) 30 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(2736,461),(2828,476),(2948,492),(3086,513),(3216,537),(3260,542),(3336,554),(3337,555),(3416,567),(3516,580),(3630,597),(3766,617),(3920,640),(4023,658)]
def c795tree : CapTree := (.slab .leaf .leaf)
theorem c795 : PaidIndex 30 795 := by
  have sub : c795bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps73u1.bounds)
  exact c795tree.paid (domain := p73.wheel) (blocks := c795bounds) (fun c h => Caps73u1.sound c (sub h)) 30 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(2552,432),(2562,434),(2582,436),(2594,439),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3282,546),(3354,559),(3444,571),(3546,586),(3668,604),(3812,625),(3844,630)]
def c796tree : CapTree := .leaf
theorem c796 : PaidIndex 30 796 := by
  have sub : c796bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps73u1.bounds)
  exact c796tree.paid (domain := p73.wheel) (blocks := c796bounds) (fun c h => Caps73u1.sound c (sub h)) 30 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(2456,415),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3674,605)]
def c797tree : CapTree := .leaf
theorem c797 : PaidIndex 30 797 := by
  have sub : c797bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps73u1.bounds)
  exact c797tree.paid (domain := p73.wheel) (blocks := c797bounds) (fun c h => Caps73u1.sound c (sub h)) 30 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(2342,398),(2366,401),(2386,405),(2410,408),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3108,516),(3182,532),(3278,545),(3372,561),(3504,577),(3511,579)]
def c798tree : CapTree := .leaf
theorem c798 : PaidIndex 30 798 := by
  have sub : c798bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps73u1.bounds)
  exact c798tree.paid (domain := p73.wheel) (blocks := c798bounds) (fun c h => Caps73u1.sound c (sub h)) 30 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(2252,384),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2880,482),(2982,496),(3086,513),(3180,531),(3290,548),(3356,560)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 30 799 := by
  have sub : c799bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps73u1.bounds)
  exact c799tree.paid (domain := p73.wheel) (blocks := c799bounds) (fun c h => Caps73u1.sound c (sub h)) 30 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(2194,377),(2274,387),(2366,401),(2466,417),(2568,435),(2598,440),(2640,447),(2674,452),(2686,454),(2740,462),(2808,472),(2882,483),(2982,496),(3086,513),(3180,531),(3207,535)]
def c800tree : CapTree := (.slab .leaf .leaf)
theorem c800 : PaidIndex 30 800 := by
  have sub : c800bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps73u1.bounds)
  exact c800tree.paid (domain := p73.wheel) (blocks := c800bounds) (fun c h => Caps73u1.sound c (sub h)) 30 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(2102,363),(2172,373),(2256,385),(2360,400),(2480,419),(2492,424),(2552,432),(2559,434),(2604,442),(2670,451),(2746,463),(2828,476),(2940,490),(3056,509),(3065,510)]
def c801tree : CapTree := (.slab .leaf .leaf)
theorem c801 : PaidIndex 30 801 := by
  have sub : c801bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps73u1.bounds)
  exact c801tree.paid (domain := p73.wheel) (blocks := c801bounds) (fun c h => Caps73u1.sound c (sub h)) 30 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(2010,350),(2072,359),(2154,370),(2256,385),(2376,403),(2410,408),(2448,413),(2483,420),(2556,433),(2636,446),(2722,460),(2826,475),(2929,489)]
def c802tree : CapTree := (.slab .leaf .leaf)
theorem c802 : PaidIndex 30 802 := by
  have sub : c802bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps73u1.bounds)
  exact c802tree.paid (domain := p73.wheel) (blocks := c802bounds) (fun c h => Caps73u1.sound c (sub h)) 30 802 (by decide +kernel)
def c803bounds : List (ℕ × ℕ) := [(1940,337),(2000,348),(2072,359),(2168,372),(2288,389),(2312,392),(2342,398),(2386,405),(2476,418),(2562,434),(2646,449),(2746,463),(2799,471)]
def c803tree : CapTree := (.slab .leaf .leaf)
theorem c803 : PaidIndex 30 803 := by
  have sub : c803bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps73u1.bounds)
  exact c803tree.paid (domain := p73.wheel) (blocks := c803bounds) (fun c h => Caps73u1.sound c (sub h)) 30 803 (by decide +kernel)
def c804bounds : List (ℕ × ℕ) := [(1832,322),(1890,329),(1956,339),(2016,351),(2100,362),(2186,375),(2194,377),(2241,383),(2246,383),(2318,393),(2390,406),(2480,419),(2562,434),(2646,449),(2675,453)]
def c804tree : CapTree := (.slab .leaf .leaf)
theorem c804 : PaidIndex 30 804 := by
  have sub : c804bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c804bounds.Sublist Caps73u1.bounds)
  exact c804tree.paid (domain := p73.wheel) (blocks := c804bounds) (fun c h => Caps73u1.sound c (sub h)) 30 804 (by decide +kernel)
def c805bounds : List (ℕ × ℕ) := [(1770,309),(1820,318),(1876,327),(1940,337),(2004,349),(2076,360),(2116,364),(2144,369),(2160,371),(2202,379),(2274,387),(2352,399),(2450,413),(2532,430),(2557,434)]
def c805tree : CapTree := (.slab .leaf .leaf)
theorem c805 : PaidIndex 30 805 := by
  have sub : c805bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c805bounds.Sublist Caps73u1.bounds)
  exact c805tree.paid (domain := p73.wheel) (blocks := c805bounds) (fun c h => Caps73u1.sound c (sub h)) 30 805 (by decide +kernel)
def c806bounds : List (ℕ × ℕ) := [(1696,297),(1756,306),(1812,316),(1872,326),(1940,337),(1988,345),(2010,350),(2034,354),(2051,357),(2064,358),(2102,363),(2154,370),(2202,379),(2274,387),(2360,400),(2444,412)]
def c806tree : CapTree := (.slab .leaf .leaf)
theorem c806 : PaidIndex 30 806 := by
  have sub : c806bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c806bounds.Sublist Caps73u1.bounds)
  exact c806tree.paid (domain := p73.wheel) (blocks := c806bounds) (fun c h => Caps73u1.sound c (sub h)) 30 806 (by decide +kernel)
def c807bounds : List (ℕ × ℕ) := [(1672,292),(1730,302),(1784,313),(1850,323),(1932,335),(1956,339),(1962,341),(1988,345),(2016,351),(2050,356),(2100,362),(2160,371),(2226,381),(2318,393),(2335,397)]
def c807tree : CapTree := (.slab .leaf .leaf)
theorem c807 : PaidIndex 30 807 := by
  have sub : c807bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c807bounds.Sublist Caps73u1.bounds)
  exact c807tree.paid (domain := p73.wheel) (blocks := c807bounds) (fun c h => Caps73u1.sound c (sub h)) 30 807 (by decide +kernel)
def c808bounds : List (ℕ × ℕ) := [(1622,286),(1682,294),(1750,305),(1816,317),(1890,329),(1898,332),(1919,334),(1932,335),(1966,342),(2000,348),(2034,354),(2076,360),(2132,367),(2194,377),(2283,388)]
def c808tree : CapTree := (.slab .leaf .leaf)
theorem c808 : PaidIndex 30 808 := by
  have sub : c808bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c808bounds.Sublist Caps73u1.bounds)
  exact c808tree.paid (domain := p73.wheel) (blocks := c808bounds) (fun c h => Caps73u1.sound c (sub h)) 30 808 (by decide +kernel)
def c809bounds : List (ℕ × ℕ) := [(1546,274),(1580,280),(1630,287),(1692,296),(1760,307),(1820,318),(1824,319),(1832,322),(1866,325),(1877,328),(1896,331),(1936,336),(1970,343),(2004,349),(2036,355),(2086,361),(2154,370),(2232,382)]
def c809tree : CapTree := (.slab .leaf .leaf)
theorem c809 : PaidIndex 30 809 := by
  have sub : c809bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c809bounds.Sublist Caps73u1.bounds)
  exact c809tree.paid (domain := p73.wheel) (blocks := c809bounds) (fun c h => Caps73u1.sound c (sub h)) 30 809 (by decide +kernel)
def c810bounds : List (ℕ × ℕ) := [(1488,259),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1772,310),(1812,316),(1854,324),(1896,331),(1956,339),(2004,349),(2064,358),(2133,368)]
def c810tree : CapTree := .leaf
theorem c810 : PaidIndex 30 810 := by
  have sub : c810bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c810bounds.Sublist Caps73u1.bounds)
  exact c810tree.paid (domain := p73.wheel) (blocks := c810bounds) (fun c h => Caps73u1.sound c (sub h)) 30 810 (by decide +kernel)
def c811bounds : List (ℕ × ℕ) := [(1422,248),(1460,255),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2038,356)]
def c811tree : CapTree := .leaf
theorem c811 : PaidIndex 30 811 := by
  have sub : c811bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c811bounds.Sublist Caps73u1.bounds)
  exact c811tree.paid (domain := p73.wheel) (blocks := c811bounds) (fun c h => Caps73u1.sound c (sub h)) 30 811 (by decide +kernel)
def c812bounds : List (ℕ × ℕ) := [(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1948,339)]
def c812tree : CapTree := .leaf
theorem c812 : PaidIndex 30 812 := by
  have sub : c812bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c812bounds.Sublist Caps73u1.bounds)
  exact c812tree.paid (domain := p73.wheel) (blocks := c812bounds) (fun c h => Caps73u1.sound c (sub h)) 30 812 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 30 j } := [⟨789, c789⟩,⟨790, c790⟩,⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩,⟨803, c803⟩,⟨804, c804⟩,⟨805, c805⟩,⟨806, c806⟩,⟨807, c807⟩,⟨808, c808⟩,⟨809, c809⟩,⟨810, c810⟩,⟨811, c811⟩,⟨812, c812⟩]
def batch : PaidBatch 30 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow30Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow30Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c813bounds : List (ℕ × ℕ) := [(1304,228),(1344,234),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1862,325)]
def c813tree : CapTree := .leaf
theorem c813 : PaidIndex 30 813 := by
  have sub : c813bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c813bounds.Sublist Caps73u1.bounds)
  exact c813tree.paid (domain := p73.wheel) (blocks := c813bounds) (fun c h => Caps73u1.sound c (sub h)) 30 813 (by decide +kernel)
def c814bounds : List (ℕ × ℕ) := [(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1448,252),(1490,260),(1535,267),(1562,276),(1584,281),(1610,285),(1650,289),(1692,296),(1742,304),(1779,312)]
def c814tree : CapTree := .leaf
theorem c814 : PaidIndex 30 814 := by
  have sub : c814bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c814bounds.Sublist Caps73u1.bounds)
  exact c814tree.paid (domain := p73.wheel) (blocks := c814bounds) (fun c h => Caps73u1.sound c (sub h)) 30 814 (by decide +kernel)
def c815bounds : List (ℕ × ℕ) := [(1194,210),(1220,215),(1254,220),(1286,226),(1332,232),(1370,240),(1412,247),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1701,299)]
def c815tree : CapTree := .leaf
theorem c815 : PaidIndex 30 815 := by
  have sub : c815bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c815bounds.Sublist Caps73u1.bounds)
  exact c815tree.paid (domain := p73.wheel) (blocks := c815bounds) (fun c h => Caps73u1.sound c (sub h)) 30 815 (by decide +kernel)
def c816bounds : List (ℕ × ℕ) := [(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1625,287)]
def c816tree : CapTree := .leaf
theorem c816 : PaidIndex 30 816 := by
  have sub : c816bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c816bounds.Sublist Caps73u1.bounds)
  exact c816tree.paid (domain := p73.wheel) (blocks := c816bounds) (fun c h => Caps73u1.sound c (sub h)) 30 816 (by decide +kernel)
def c817bounds : List (ℕ × ℕ) := [(1092,193),(1116,197),(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1553,276)]
def c817tree : CapTree := .leaf
theorem c817 : PaidIndex 30 817 := by
  have sub : c817bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c817bounds.Sublist Caps73u1.bounds)
  exact c817tree.paid (domain := p73.wheel) (blocks := c817bounds) (fun c h => Caps73u1.sound c (sub h)) 30 817 (by decide +kernel)
def c818bounds : List (ℕ × ℕ) := [(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1484,259)]
def c818tree : CapTree := .leaf
theorem c818 : PaidIndex 30 818 := by
  have sub : c818bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c818bounds.Sublist Caps73u1.bounds)
  exact c818tree.paid (domain := p73.wheel) (blocks := c818bounds) (fun c h => Caps73u1.sound c (sub h)) 30 818 (by decide +kernel)
def c819bounds : List (ℕ × ℕ) := [(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1419,248)]
def c819tree : CapTree := .leaf
theorem c819 : PaidIndex 30 819 := by
  have sub : c819bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c819bounds.Sublist Caps73u1.bounds)
  exact c819tree.paid (domain := p73.wheel) (blocks := c819bounds) (fun c h => Caps73u1.sound c (sub h)) 30 819 (by decide +kernel)
def c820bounds : List (ℕ × ℕ) := [(960,171),(980,175),(998,178),(1020,182),(1046,186),(1070,190),(1106,195),(1134,201),(1180,207),(1220,215),(1266,222),(1322,231),(1356,236)]
def c820tree : CapTree := .leaf
theorem c820 : PaidIndex 30 820 := by
  have sub : c820bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c820bounds.Sublist Caps73u1.bounds)
  exact c820tree.paid (domain := p73.wheel) (blocks := c820bounds) (fun c h => Caps73u1.sound c (sub h)) 30 820 (by decide +kernel)
def c821bounds : List (ℕ × ℕ) := [(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1296,227)]
def c821tree : CapTree := .leaf
theorem c821 : PaidIndex 30 821 := by
  have sub : c821bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c821bounds.Sublist Caps73u1.bounds)
  exact c821tree.paid (domain := p73.wheel) (blocks := c821bounds) (fun c h => Caps73u1.sound c (sub h)) 30 821 (by decide +kernel)
def c822bounds : List (ℕ × ℕ) := [(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1124,199),(1172,206),(1220,215),(1238,218)]
def c822tree : CapTree := .leaf
theorem c822 : PaidIndex 30 822 := by
  have sub : c822bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c822bounds.Sublist Caps73u1.bounds)
  exact c822tree.paid (domain := p73.wheel) (blocks := c822bounds) (fun c h => Caps73u1.sound c (sub h)) 30 822 (by decide +kernel)
def c823bounds : List (ℕ × ℕ) := [(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1183,208)]
def c823tree : CapTree := .leaf
theorem c823 : PaidIndex 30 823 := by
  have sub : c823bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c823bounds.Sublist Caps73u1.bounds)
  exact c823tree.paid (domain := p73.wheel) (blocks := c823bounds) (fun c h => Caps73u1.sound c (sub h)) 30 823 (by decide +kernel)
def c824bounds : List (ℕ × ℕ) := [(838,152),(848,154),(860,156),(872,158),(890,161),(908,164),(932,167),(966,172),(998,178),(1026,184),(1068,189),(1116,197),(1157,205)]
def c824tree : CapTree := .leaf
theorem c824 : PaidIndex 30 824 := by
  have sub : c824bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c824bounds.Sublist Caps73u1.bounds)
  exact c824tree.paid (domain := p73.wheel) (blocks := c824bounds) (fun c h => Caps73u1.sound c (sub h)) 30 824 (by decide +kernel)
def c825bounds : List (ℕ × ℕ) := [(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1131,201)]
def c825tree : CapTree := .leaf
theorem c825 : PaidIndex 30 825 := by
  have sub : c825bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c825bounds.Sublist Caps73u1.bounds)
  exact c825tree.paid (domain := p73.wheel) (blocks := c825bounds) (fun c h => Caps73u1.sound c (sub h)) 30 825 (by decide +kernel)
def c826bounds : List (ℕ × ℕ) := [(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1081,192)]
def c826tree : CapTree := .leaf
theorem c826 : PaidIndex 30 826 := by
  have sub : c826bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c826bounds.Sublist Caps73u1.bounds)
  exact c826tree.paid (domain := p73.wheel) (blocks := c826bounds) (fun c h => Caps73u1.sound c (sub h)) 30 826 (by decide +kernel)
def c827bounds : List (ℕ × ℕ) := [(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1033,185)]
def c827tree : CapTree := .leaf
theorem c827 : PaidIndex 30 827 := by
  have sub : c827bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c827bounds.Sublist Caps73u1.bounds)
  exact c827tree.paid (domain := p73.wheel) (blocks := c827bounds) (fun c h => Caps73u1.sound c (sub h)) 30 827 (by decide +kernel)
def c828bounds : List (ℕ × ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(987,176)]
def c828tree : CapTree := .leaf
theorem c828 : PaidIndex 30 828 := by
  have sub : c828bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c828bounds.Sublist Caps73u1.bounds)
  exact c828tree.paid (domain := p73.wheel) (blocks := c828bounds) (fun c h => Caps73u1.sound c (sub h)) 30 828 (by decide +kernel)
def c829bounds : List (ℕ × ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(936,168),(944,170)]
def c829tree : CapTree := .leaf
theorem c829 : PaidIndex 30 829 := by
  have sub : c829bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c829bounds.Sublist Caps73u1.bounds)
  exact c829tree.paid (domain := p73.wheel) (blocks := c829bounds) (fun c h => Caps73u1.sound c (sub h)) 30 829 (by decide +kernel)
def c830bounds : List (ℕ × ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(902,163)]
def c830tree : CapTree := .leaf
theorem c830 : PaidIndex 30 830 := by
  have sub : c830bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c830bounds.Sublist Caps73u1.bounds)
  exact c830tree.paid (domain := p73.wheel) (blocks := c830bounds) (fun c h => Caps73u1.sound c (sub h)) 30 830 (by decide +kernel)
def c831bounds : List (ℕ × ℕ) := [(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(744,136),(762,139),(788,143),(812,148),(838,152),(862,157)]
def c831tree : CapTree := .leaf
theorem c831 : PaidIndex 30 831 := by
  have sub : c831bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c831bounds.Sublist Caps73u1.bounds)
  exact c831tree.paid (domain := p73.wheel) (blocks := c831bounds) (fun c h => Caps73u1.sound c (sub h)) 30 831 (by decide +kernel)
def c832bounds : List (ℕ × ℕ) := [(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(824,151)]
def c832tree : CapTree := .leaf
theorem c832 : PaidIndex 30 832 := by
  have sub : c832bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c832bounds.Sublist Caps73u1.bounds)
  exact c832tree.paid (domain := p73.wheel) (blocks := c832bounds) (fun c h => Caps73u1.sound c (sub h)) 30 832 (by decide +kernel)
def c833bounds : List (ℕ × ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(787,143)]
def c833tree : CapTree := .leaf
theorem c833 : PaidIndex 30 833 := by
  have sub : c833bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c833bounds.Sublist Caps73u1.bounds)
  exact c833tree.paid (domain := p73.wheel) (blocks := c833bounds) (fun c h => Caps73u1.sound c (sub h)) 30 833 (by decide +kernel)
def c834bounds : List (ℕ × ℕ) := [(546,102),(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(752,138)]
def c834tree : CapTree := .leaf
theorem c834 : PaidIndex 30 834 := by
  have sub : c834bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c834bounds.Sublist Caps73u1.bounds)
  exact c834tree.paid (domain := p73.wheel) (blocks := c834bounds) (fun c h => Caps73u1.sound c (sub h)) 30 834 (by decide +kernel)
def c835bounds : List (ℕ × ℕ) := [(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(719,132)]
def c835tree : CapTree := .leaf
theorem c835 : PaidIndex 30 835 := by
  have sub : c835bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c835bounds.Sublist Caps73u1.bounds)
  exact c835tree.paid (domain := p73.wheel) (blocks := c835bounds) (fun c h => Caps73u1.sound c (sub h)) 30 835 (by decide +kernel)
def c836bounds : List (ℕ × ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(687,128)]
def c836tree : CapTree := .leaf
theorem c836 : PaidIndex 30 836 := by
  have sub : c836bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c836bounds.Sublist Caps73u1.bounds)
  exact c836tree.paid (domain := p73.wheel) (blocks := c836bounds) (fun c h => Caps73u1.sound c (sub h)) 30 836 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 30 j } := [⟨813, c813⟩,⟨814, c814⟩,⟨815, c815⟩,⟨816, c816⟩,⟨817, c817⟩,⟨818, c818⟩,⟨819, c819⟩,⟨820, c820⟩,⟨821, c821⟩,⟨822, c822⟩,⟨823, c823⟩,⟨824, c824⟩,⟨825, c825⟩,⟨826, c826⟩,⟨827, c827⟩,⟨828, c828⟩,⟨829, c829⟩,⟨830, c830⟩,⟨831, c831⟩,⟨832, c832⟩,⟨833, c833⟩,⟨834, c834⟩,⟨835, c835⟩,⟨836, c836⟩]
def batch : PaidBatch 30 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow30Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow30Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c837bounds : List (ℕ × ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(657,122)]
def c837tree : CapTree := .leaf
theorem c837 : PaidIndex 30 837 := by
  have sub : c837bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c837bounds.Sublist Caps73u1.bounds)
  exact c837tree.paid (domain := p73.wheel) (blocks := c837bounds) (fun c h => Caps73u1.sound c (sub h)) 30 837 (by decide +kernel)
def c838bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(628,116)]
def c838tree : CapTree := .leaf
theorem c838 : PaidIndex 30 838 := by
  have sub : c838bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c838bounds.Sublist Caps73u1.bounds)
  exact c838tree.paid (domain := p73.wheel) (blocks := c838bounds) (fun c h => Caps73u1.sound c (sub h)) 30 838 (by decide +kernel)
def c839bounds : List (ℕ × ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(600,112)]
def c839tree : CapTree := .leaf
theorem c839 : PaidIndex 30 839 := by
  have sub : c839bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c839bounds.Sublist Caps73u1.bounds)
  exact c839tree.paid (domain := p73.wheel) (blocks := c839bounds) (fun c h => Caps73u1.sound c (sub h)) 30 839 (by decide +kernel)
def c840bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(586,109)]
def c840tree : CapTree := .leaf
theorem c840 : PaidIndex 30 840 := by
  have sub : c840bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c840bounds.Sublist Caps73u1.bounds)
  exact c840tree.paid (domain := p73.wheel) (blocks := c840bounds) (fun c h => Caps73u1.sound c (sub h)) 30 840 (by decide +kernel)
def c841bounds : List (ℕ × ℕ) := [(422,80),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(573,108)]
def c841tree : CapTree := .leaf
theorem c841 : PaidIndex 30 841 := by
  have sub : c841bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c841bounds.Sublist Caps73u1.bounds)
  exact c841tree.paid (domain := p73.wheel) (blocks := c841bounds) (fun c h => Caps73u1.sound c (sub h)) 30 841 (by decide +kernel)
def c842bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(548,103)]
def c842tree : CapTree := .leaf
theorem c842 : PaidIndex 30 842 := by
  have sub : c842bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c842bounds.Sublist Caps73u1.bounds)
  exact c842tree.paid (domain := p73.wheel) (blocks := c842bounds) (fun c h => Caps73u1.sound c (sub h)) 30 842 (by decide +kernel)
def c843bounds : List (ℕ × ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99)]
def c843tree : CapTree := .leaf
theorem c843 : PaidIndex 30 843 := by
  have sub : c843bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c843bounds.Sublist Caps73u1.bounds)
  exact c843tree.paid (domain := p73.wheel) (blocks := c843bounds) (fun c h => Caps73u1.sound c (sub h)) 30 843 (by decide +kernel)
def c844bounds : List (ℕ × ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(501,94)]
def c844tree : CapTree := .leaf
theorem c844 : PaidIndex 30 844 := by
  have sub : c844bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c844bounds.Sublist Caps73u1.bounds)
  exact c844tree.paid (domain := p73.wheel) (blocks := c844bounds) (fun c h => Caps73u1.sound c (sub h)) 30 844 (by decide +kernel)
def c845bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(478,91)]
def c845tree : CapTree := .leaf
theorem c845 : PaidIndex 30 845 := by
  have sub : c845bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c845bounds.Sublist Caps73u1.bounds)
  exact c845tree.paid (domain := p73.wheel) (blocks := c845bounds) (fun c h => Caps73u1.sound c (sub h)) 30 845 (by decide +kernel)
def c846bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(457,88)]
def c846tree : CapTree := .leaf
theorem c846 : PaidIndex 30 846 := by
  have sub : c846bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c846bounds.Sublist Caps73u1.bounds)
  exact c846tree.paid (domain := p73.wheel) (blocks := c846bounds) (fun c h => Caps73u1.sound c (sub h)) 30 846 (by decide +kernel)
def c847bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(410,78),(422,80),(437,83)]
def c847tree : CapTree := .leaf
theorem c847 : PaidIndex 30 847 := by
  have sub : c847bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c847bounds.Sublist Caps73u1.bounds)
  exact c847tree.paid (domain := p73.wheel) (blocks := c847bounds) (fun c h => Caps73u1.sound c (sub h)) 30 847 (by decide +kernel)
def c848bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(410,78),(418,79)]
def c848tree : CapTree := .leaf
theorem c848 : PaidIndex 30 848 := by
  have sub : c848bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c848bounds.Sublist Caps73u1.bounds)
  exact c848tree.paid (domain := p73.wheel) (blocks := c848bounds) (fun c h => Caps73u1.sound c (sub h)) 30 848 (by decide +kernel)
def c849bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(399,78)]
def c849tree : CapTree := .leaf
theorem c849 : PaidIndex 30 849 := by
  have sub : c849bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c849bounds.Sublist Caps73u1.bounds)
  exact c849tree.paid (domain := p73.wheel) (blocks := c849bounds) (fun c h => Caps73u1.sound c (sub h)) 30 849 (by decide +kernel)
def c850bounds : List (ℕ × ℕ) := [(288,57),(296,58),(304,60),(310,61),(318,62),(330,64),(346,66),(366,70),(381,74)]
def c850tree : CapTree := .leaf
theorem c850 : PaidIndex 30 850 := by
  have sub : c850bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c850bounds.Sublist Caps73u1.bounds)
  exact c850tree.paid (domain := p73.wheel) (blocks := c850bounds) (fun c h => Caps73u1.sound c (sub h)) 30 850 (by decide +kernel)
def c851bounds : List (ℕ × ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(365,70)]
def c851tree : CapTree := .leaf
theorem c851 : PaidIndex 30 851 := by
  have sub : c851bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c851bounds.Sublist Caps73u1.bounds)
  exact c851tree.paid (domain := p73.wheel) (blocks := c851bounds) (fun c h => Caps73u1.sound c (sub h)) 30 851 (by decide +kernel)
def c852bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(348,67)]
def c852tree : CapTree := .leaf
theorem c852 : PaidIndex 30 852 := by
  have sub : c852bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c852bounds.Sublist Caps73u1.bounds)
  exact c852tree.paid (domain := p73.wheel) (blocks := c852bounds) (fun c h => Caps73u1.sound c (sub h)) 30 852 (by decide +kernel)
def c853bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(318,62),(333,65)]
def c853tree : CapTree := .leaf
theorem c853 : PaidIndex 30 853 := by
  have sub : c853bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c853bounds.Sublist Caps73u1.bounds)
  exact c853tree.paid (domain := p73.wheel) (blocks := c853bounds) (fun c h => Caps73u1.sound c (sub h)) 30 853 (by decide +kernel)
def c854bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62)]
def c854tree : CapTree := .leaf
theorem c854 : PaidIndex 30 854 := by
  have sub : c854bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c854bounds.Sublist Caps73u1.bounds)
  exact c854tree.paid (domain := p73.wheel) (blocks := c854bounds) (fun c h => Caps73u1.sound c (sub h)) 30 854 (by decide +kernel)
def c855bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(304,60)]
def c855tree : CapTree := .leaf
theorem c855 : PaidIndex 30 855 := by
  have sub : c855bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c855bounds.Sublist Caps73u1.bounds)
  exact c855tree.paid (domain := p73.wheel) (blocks := c855bounds) (fun c h => Caps73u1.sound c (sub h)) 30 855 (by decide +kernel)
def c856bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(297,59)]
def c856tree : CapTree := .leaf
theorem c856 : PaidIndex 30 856 := by
  have sub : c856bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c856bounds.Sublist Caps73u1.bounds)
  exact c856tree.paid (domain := p73.wheel) (blocks := c856bounds) (fun c h => Caps73u1.sound c (sub h)) 30 856 (by decide +kernel)
def c857bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(278,56),(291,58)]
def c857tree : CapTree := .leaf
theorem c857 : PaidIndex 30 857 := by
  have sub : c857bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c857bounds.Sublist Caps73u1.bounds)
  exact c857tree.paid (domain := p73.wheel) (blocks := c857bounds) (fun c h => Caps73u1.sound c (sub h)) 30 857 (by decide +kernel)
def c858bounds : List (ℕ × ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56)]
def c858tree : CapTree := .leaf
theorem c858 : PaidIndex 30 858 := by
  have sub : c858bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c858bounds.Sublist Caps73u1.bounds)
  exact c858tree.paid (domain := p73.wheel) (blocks := c858bounds) (fun c h => Caps73u1.sound c (sub h)) 30 858 (by decide +kernel)
def c859bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(266,53)]
def c859tree : CapTree := .leaf
theorem c859 : PaidIndex 30 859 := by
  have sub : c859bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c859bounds.Sublist Caps73u1.bounds)
  exact c859tree.paid (domain := p73.wheel) (blocks := c859bounds) (fun c h => Caps73u1.sound c (sub h)) 30 859 (by decide +kernel)
def c860bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(254,52)]
def c860tree : CapTree := .leaf
theorem c860 : PaidIndex 30 860 := by
  have sub : c860bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c860bounds.Sublist Caps73u1.bounds)
  exact c860tree.paid (domain := p73.wheel) (blocks := c860bounds) (fun c h => Caps73u1.sound c (sub h)) 30 860 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 30 j } := [⟨837, c837⟩,⟨838, c838⟩,⟨839, c839⟩,⟨840, c840⟩,⟨841, c841⟩,⟨842, c842⟩,⟨843, c843⟩,⟨844, c844⟩,⟨845, c845⟩,⟨846, c846⟩,⟨847, c847⟩,⟨848, c848⟩,⟨849, c849⟩,⟨850, c850⟩,⟨851, c851⟩,⟨852, c852⟩,⟨853, c853⟩,⟨854, c854⟩,⟨855, c855⟩,⟨856, c856⟩,⟨857, c857⟩,⟨858, c858⟩,⟨859, c859⟩,⟨860, c860⟩]
def batch : PaidBatch 30 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow30Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow30Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c861bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(243,50)]
def c861tree : CapTree := .leaf
theorem c861 : PaidIndex 30 861 := by
  have sub : c861bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c861bounds.Sublist Caps73u1.bounds)
  exact c861tree.paid (domain := p73.wheel) (blocks := c861bounds) (fun c h => Caps73u1.sound c (sub h)) 30 861 (by decide +kernel)
def c862bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(232,48)]
def c862tree : CapTree := .leaf
theorem c862 : PaidIndex 30 862 := by
  have sub : c862bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c862bounds.Sublist Caps73u1.bounds)
  exact c862tree.paid (domain := p73.wheel) (blocks := c862bounds) (fun c h => Caps73u1.sound c (sub h)) 30 862 (by decide +kernel)
def c863bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(222,47)]
def c863tree : CapTree := .leaf
theorem c863 : PaidIndex 30 863 := by
  have sub : c863bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c863bounds.Sublist Caps73u1.bounds)
  exact c863tree.paid (domain := p73.wheel) (blocks := c863bounds) (fun c h => Caps73u1.sound c (sub h)) 30 863 (by decide +kernel)
def c864bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(212,44)]
def c864tree : CapTree := .leaf
theorem c864 : PaidIndex 30 864 := by
  have sub : c864bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c864bounds.Sublist Caps73u1.bounds)
  exact c864tree.paid (domain := p73.wheel) (blocks := c864bounds) (fun c h => Caps73u1.sound c (sub h)) 30 864 (by decide +kernel)
def c865bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(202,43)]
def c865tree : CapTree := .leaf
theorem c865 : PaidIndex 30 865 := by
  have sub : c865bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c865bounds.Sublist Caps73u1.bounds)
  exact c865tree.paid (domain := p73.wheel) (blocks := c865bounds) (fun c h => Caps73u1.sound c (sub h)) 30 865 (by decide +kernel)
def c866bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(194,41)]
def c866tree : CapTree := .leaf
theorem c866 : PaidIndex 30 866 := by
  have sub : c866bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c866bounds.Sublist Caps73u1.bounds)
  exact c866tree.paid (domain := p73.wheel) (blocks := c866bounds) (fun c h => Caps73u1.sound c (sub h)) 30 866 (by decide +kernel)
def c867bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(185,39)]
def c867tree : CapTree := .leaf
theorem c867 : PaidIndex 30 867 := by
  have sub : c867bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c867bounds.Sublist Caps73u1.bounds)
  exact c867tree.paid (domain := p73.wheel) (blocks := c867bounds) (fun c h => Caps73u1.sound c (sub h)) 30 867 (by decide +kernel)
def c868bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(177,38)]
def c868tree : CapTree := .leaf
theorem c868 : PaidIndex 30 868 := by
  have sub : c868bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c868bounds.Sublist Caps73u1.bounds)
  exact c868tree.paid (domain := p73.wheel) (blocks := c868bounds) (fun c h => Caps73u1.sound c (sub h)) 30 868 (by decide +kernel)
def c869bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(169,37)]
def c869tree : CapTree := .leaf
theorem c869 : PaidIndex 30 869 := by
  have sub : c869bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c869bounds.Sublist Caps73u1.bounds)
  exact c869tree.paid (domain := p73.wheel) (blocks := c869bounds) (fun c h => Caps73u1.sound c (sub h)) 30 869 (by decide +kernel)
def c870bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35)]
def c870tree : CapTree := .leaf
theorem c870 : PaidIndex 30 870 := by
  have sub : c870bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c870bounds.Sublist Caps73u1.bounds)
  exact c870tree.paid (domain := p73.wheel) (blocks := c870bounds) (fun c h => Caps73u1.sound c (sub h)) 30 870 (by decide +kernel)
def c871bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(154,33)]
def c871tree : CapTree := .leaf
theorem c871 : PaidIndex 30 871 := by
  have sub : c871bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c871bounds.Sublist Caps73u1.bounds)
  exact c871tree.paid (domain := p73.wheel) (blocks := c871bounds) (fun c h => Caps73u1.sound c (sub h)) 30 871 (by decide +kernel)
def c872bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(151,32)]
def c872tree : CapTree := .leaf
theorem c872 : PaidIndex 30 872 := by
  have sub : c872bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c872bounds.Sublist Caps73u1.bounds)
  exact c872tree.paid (domain := p73.wheel) (blocks := c872bounds) (fun c h => Caps73u1.sound c (sub h)) 30 872 (by decide +kernel)
def c873bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(148,32)]
def c873tree : CapTree := .leaf
theorem c873 : PaidIndex 30 873 := by
  have sub : c873bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c873bounds.Sublist Caps73u1.bounds)
  exact c873tree.paid (domain := p73.wheel) (blocks := c873bounds) (fun c h => Caps73u1.sound c (sub h)) 30 873 (by decide +kernel)
def c874bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(141,31)]
def c874tree : CapTree := .leaf
theorem c874 : PaidIndex 30 874 := by
  have sub : c874bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c874bounds.Sublist Caps73u1.bounds)
  exact c874tree.paid (domain := p73.wheel) (blocks := c874bounds) (fun c h => Caps73u1.sound c (sub h)) 30 874 (by decide +kernel)
def c875bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(135,29)]
def c875tree : CapTree := .leaf
theorem c875 : PaidIndex 30 875 := by
  have sub : c875bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c875bounds.Sublist Caps73u1.bounds)
  exact c875tree.paid (domain := p73.wheel) (blocks := c875bounds) (fun c h => Caps73u1.sound c (sub h)) 30 875 (by decide +kernel)
def c876bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(129,28)]
def c876tree : CapTree := .leaf
theorem c876 : PaidIndex 30 876 := by
  have sub : c876bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c876bounds.Sublist Caps73u1.bounds)
  exact c876tree.paid (domain := p73.wheel) (blocks := c876bounds) (fun c h => Caps73u1.sound c (sub h)) 30 876 (by decide +kernel)
def c877bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(123,27)]
def c877tree : CapTree := .leaf
theorem c877 : PaidIndex 30 877 := by
  have sub : c877bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c877bounds.Sublist Caps73u1.bounds)
  exact c877tree.paid (domain := p73.wheel) (blocks := c877bounds) (fun c h => Caps73u1.sound c (sub h)) 30 877 (by decide +kernel)
def c878bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(118,26)]
def c878tree : CapTree := .leaf
theorem c878 : PaidIndex 30 878 := by
  have sub : c878bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c878bounds.Sublist Caps73u1.bounds)
  exact c878tree.paid (domain := p73.wheel) (blocks := c878bounds) (fun c h => Caps73u1.sound c (sub h)) 30 878 (by decide +kernel)
def c879bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(113,25)]
def c879tree : CapTree := .leaf
theorem c879 : PaidIndex 30 879 := by
  have sub : c879bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c879bounds.Sublist Caps73u1.bounds)
  exact c879tree.paid (domain := p73.wheel) (blocks := c879bounds) (fun c h => Caps73u1.sound c (sub h)) 30 879 (by decide +kernel)
def c939bounds : List (ℕ × ℕ) := [(8,3),(9,4)]
def c939tree : CapTree := (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf))) (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf (.cut .leaf .leaf))))) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))))
theorem c939 : PaidIndex 30 939 := by
  have sub : c939bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c939bounds.Sublist Caps73u1.bounds)
  exact c939tree.paid (domain := p73.wheel) (blocks := c939bounds) (fun c h => Caps73u1.sound c (sub h)) 30 939 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 30 j } := [⟨861, c861⟩,⟨862, c862⟩,⟨863, c863⟩,⟨864, c864⟩,⟨865, c865⟩,⟨866, c866⟩,⟨867, c867⟩,⟨868, c868⟩,⟨869, c869⟩,⟨870, c870⟩,⟨871, c871⟩,⟨872, c872⟩,⟨873, c873⟩,⟨874, c874⟩,⟨875, c875⟩,⟨876, c876⟩,⟨877, c877⟩,⟨878, c878⟩,⟨879, c879⟩,⟨939, c939⟩]
def batch : PaidBatch 30 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 20 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow30Part05
