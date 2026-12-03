import CapsGroup97
import AllLayers
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c635bounds : List (ℕ × ℕ) := [(21150,3102),(21520,3158),(21900,3212),(22350,3271),(22840,3338),(23400,3411),(24010,3495),(24700,3585),(25440,3689),(26320,3799),(27110,3908),(27240,3929),(27340,3945),(27620,3978),(27750,3996),(27910,4018),(28270,4061),(28630,4113),(29010,4164),(29450,4222),(29970,4286),(30510,4359),(31170,4439),(31860,4536),(32610,4636),(33460,4745),(34480,4869),(35570,5018),(35900,5064)]
def c635tree : CapTree := (.slab .leaf .leaf)
theorem c635 : PaidIndex 25 635 := by
  have sub : c635bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c635bounds.Sublist Caps97u10.bounds)
  exact c635tree.paid (domain := p97.wheel) (blocks := c635bounds) (fun c h => Caps97u10.sound c (sub h)) 25 635 (by decide +kernel)
def c636bounds : List (ℕ × ℕ) := [(20360,3005),(20620,3040),(20960,3078),(21330,3129),(21690,3183),(22080,3236),(22500,3298),(23030,3359),(23600,3438),(24240,3523),(24920,3620),(25690,3721),(26140,3781),(26350,3804),(26580,3833),(26610,3837),(26820,3867),(26860,3873),(27090,3903),(27330,3942),(27610,3977),(27910,4018),(28270,4061),(28630,4113),(29010,4164),(29450,4222),(29970,4286),(30510,4359),(31170,4439),(31860,4536),(32610,4636),(33460,4745),(34480,4869),(34720,4899)]
def c636tree : CapTree := (.slab .leaf .leaf)
theorem c636 : PaidIndex 25 636 := by
  have sub : c636bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c636bounds.Sublist Caps97u10.bounds)
  exact c636tree.paid (domain := p97.wheel) (blocks := c636bounds) (fun c h => Caps97u10.sound c (sub h)) 25 636 (by decide +kernel)
def c637bounds : List (ℕ × ℕ) := [(20060,2961),(20330,3001),(20620,3040),(20990,3085),(21390,3140),(21800,3199),(22270,3261),(22810,3331),(23410,3412),(24080,3502),(24850,3602),(25670,3717),(25710,3725),(25900,3747),(25990,3762),(26080,3774),(26330,3801),(26610,3837),(26880,3876),(27180,3917),(27480,3960),(27800,4005),(28180,4051),(28590,4108),(29020,4167),(29490,4230),(30070,4299),(30720,4382),(31460,4477),(32280,4586),(33190,4705),(33570,4753)]
def c637tree : CapTree := (.slab .leaf .leaf)
theorem c637 : PaidIndex 25 637 := by
  have sub : c637bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c637bounds.Sublist Caps97u10.bounds)
  exact c637tree.paid (domain := p97.wheel) (blocks := c637bounds) (fun c h => Caps97u10.sound c (sub h)) 25 637 (by decide +kernel)
def c638bounds : List (ℕ × ℕ) := [(19720,2914),(19960,2949),(20250,2986),(20550,3029),(20880,3074),(21290,3123),(21690,3183),(22150,3245),(22680,3313),(23280,3393),(23900,3483),(24630,3575),(25260,3666),(25380,3682),(25410,3685),(25540,3698),(25570,3705),(25690,3721),(25890,3743),(26080,3774),(26330,3801),(26610,3837),(26880,3876),(27180,3917),(27480,3960),(27800,4005),(28180,4051),(28590,4108),(29020,4167),(29490,4230),(30070,4299),(30720,4382),(31460,4477),(32280,4586),(33010,4684)]
def c638tree : CapTree := (.slab .leaf .leaf)
theorem c638 : PaidIndex 25 638 := by
  have sub : c638bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c638bounds.Sublist Caps97u10.bounds)
  exact c638tree.paid (domain := p97.wheel) (blocks := c638bounds) (fun c h => Caps97u10.sound c (sub h)) 25 638 (by decide +kernel)
def c639bounds : List (ℕ × ℕ) := [(19050,2824),(19260,2852),(19510,2883),(19780,2919),(20060,2961),(20350,3003),(20680,3046),(21040,3095),(21470,3149),(21900,3212),(22380,3277),(22910,3350),(23570,3429),(24260,3527),(24440,3550),(24540,3564),(24660,3578),(24760,3597),(24890,3611),(24970,3629),(25020,3632),(25110,3642),(25150,3651),(25230,3660),(25350,3679),(25500,3696),(25680,3718),(25890,3743),(26100,3776),(26370,3807),(26700,3846),(27000,3894),(27280,3937),(27620,3978),(28000,4028),(28420,4083),(28830,4143),(29320,4204),(29860,4275),(30480,4355),(31210,4445),(32030,4552),(32460,4613)]
def c639tree : CapTree := (.slab .leaf .leaf)
theorem c639 : PaidIndex 25 639 := by
  have sub : c639bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c639bounds.Sublist Caps97u10.bounds)
  exact c639tree.paid (domain := p97.wheel) (blocks := c639bounds) (fun c h => Caps97u10.sound c (sub h)) 25 639 (by decide +kernel)
def c640bounds : List (ℕ × ℕ) := [(18460,2742),(18650,2768),(18820,2797),(19040,2822),(19280,2856),(19570,2891),(19870,2936),(20200,2980),(20550,3029),(20980,3083),(21430,3146),(21910,3215),(22420,3287),(23050,3363),(23610,3440),(23690,3451),(23730,3458),(23760,3462),(23830,3472),(23900,3483),(24000,3492),(24120,3507),(24240,3523),(24340,3538),(24390,3541),(24540,3564),(24710,3587),(24890,3611),(25050,3638),(25230,3660),(25430,3688),(25670,3717),(25920,3751),(26190,3788),(26550,3828),(26890,3880),(27240,3929),(27630,3980),(28090,4038),(28580,4106),(29090,4176),(29720,4252),(30400,4344),(31200,4443),(31380,4467)]
def c640tree : CapTree := (.slab .leaf .leaf)
theorem c640 : PaidIndex 25 640 := by
  have sub : c640bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c640bounds.Sublist Caps97u10.bounds)
  exact c640tree.paid (domain := p97.wheel) (blocks := c640bounds) (fun c h => Caps97u10.sound c (sub h)) 25 640 (by decide +kernel)
def c641bounds : List (ℕ × ℕ) := [(17820,2658),(17920,2674),(18060,2690),(18200,2710),(18370,2732),(18560,2757),(18760,2786),(18990,2815),(19250,2849),(19560,2888),(19870,2936),(20210,2982),(20590,3033),(21010,3090),(21500,3154),(22020,3227),(22590,3306),(23130,3377),(23270,3391),(23540,3426),(23560,3428),(23950,3488),(24420,3547),(24910,3618),(25440,3689),(26050,3768),(26140,3781),(26480,3822),(26730,3852),(26860,3873),(27240,3929),(27650,3984),(28140,4043),(28640,4115),(29210,4189),(29850,4272),(30340,4339)]
def c641tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c641 : PaidIndex 25 641 := by
  have sub : c641bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c641bounds.Sublist Caps97u10.bounds)
  exact c641tree.paid (domain := p97.wheel) (blocks := c641bounds) (fun c h => Caps97u10.sound c (sub h)) 25 641 (by decide +kernel)
def c642bounds : List (ℕ × ℕ) := [(17260,2579),(17380,2596),(17520,2613),(17640,2632),(17780,2652),(17920,2674),(18100,2696),(18300,2723),(18530,2752),(18760,2786),(19040,2822),(19350,2864),(19690,2911),(20060,2961),(20460,3018),(20960,3078),(21490,3153),(22050,3231),(22370,3275),(22690,3317),(22710,3319),(22800,3329),(23100,3371),(23570,3429),(24030,3499),(24570,3568),(25130,3646),(25260,3666),(25550,3700),(25770,3731),(25860,3739),(25890,3743),(26290,3795),(26730,3852),(27180,3917),(27650,3984),(28230,4053),(28810,4138),(29340,4208)]
def c642tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c642 : PaidIndex 25 642 := by
  have sub : c642bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c642bounds.Sublist Caps97u10.bounds)
  exact c642tree.paid (domain := p97.wheel) (blocks := c642bounds) (fun c h => Caps97u10.sound c (sub h)) 25 642 (by decide +kernel)
def c643bounds : List (ℕ × ℕ) := [(16680,2502),(16790,2514),(16880,2530),(16970,2543),(17070,2556),(17190,2570),(17340,2590),(17520,2613),(17710,2640),(17890,2668),(18100,2696),(18340,2728),(18630,2764),(18950,2807),(19280,2856),(19650,2905),(20060,2961),(20500,3023),(21000,3086),(21560,3165),(21630,3175),(21940,3217),(22060,3235),(22280,3263),(22680,3313),(23100,3371),(23590,3434),(24130,3509),(24450,3552),(24720,3589),(24970,3629),(25020,3632),(25260,3666),(25590,3709),(25950,3757),(26420,3810),(26880,3876),(27390,3947),(27970,4022),(28370,4076)]
def c643tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c643 : PaidIndex 25 643 := by
  have sub : c643bounds ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : c643bounds.Sublist Caps97u10.bounds)
  exact c643tree.paid (domain := p97.wheel) (blocks := c643bounds) (fun c h => Caps97u10.sound c (sub h)) 25 643 (by decide +kernel)
def c644bounds : List (ℕ × ℕ) := [(16524,2426),(16984,2491),(17524,2560),(18156,2642),(18856,2737),(19620,2843),(20472,2958),(21068,3034),(21344,3070),(21508,3095),(22000,3160),(22528,3231),(23148,3308),(23848,3400),(24652,3503),(25500,3621),(26472,3746),(27424,3866)]
def c644tree : CapTree := (.slab .leaf .leaf)
theorem c644 : PaidIndex 25 644 := by
  have sub : c644bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c644bounds.Sublist Caps97u4.bounds)
  exact c644tree.paid (domain := p97.wheel) (blocks := c644bounds) (fun c h => Caps97u4.sound c (sub h)) 25 644 (by decide +kernel)
def c645bounds : List (ℕ × ℕ) := [(16028,2358),(16524,2426),(17076,2501),(17700,2584),(18440,2679),(19260,2791),(20160,2915),(20372,2947),(20656,2983),(20832,3004),(21360,3071),(21932,3150),(22544,3234),(23256,3324),(24080,3429),(24996,3550),(25984,3686),(26516,3753)]
def c645tree : CapTree := (.slab .leaf .leaf)
theorem c645 : PaidIndex 25 645 := by
  have sub : c645bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c645bounds.Sublist Caps97u4.bounds)
  exact c645tree.paid (domain := p97.wheel) (blocks := c645bounds) (fun c h => Caps97u4.sound c (sub h)) 25 645 (by decide +kernel)
def c646bounds : List (ℕ × ℕ) := [(15468,2285),(15888,2342),(16388,2406),(16920,2481),(17532,2562),(18228,2654),(18984,2759),(19696,2854),(19868,2874),(19988,2893),(20092,2906),(20508,2964),(21004,3026),(21536,3099),(22144,3177),(22808,3267),(23588,3365),(24504,3480),(25460,3615),(25640,3639)]
def c646tree : CapTree := (.slab .leaf .leaf)
theorem c646 : PaidIndex 25 646 := by
  have sub : c646bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c646bounds.Sublist Caps97u4.bounds)
  exact c646tree.paid (domain := p97.wheel) (blocks := c646bounds) (fun c h => Caps97u4.sound c (sub h)) 25 646 (by decide +kernel)
def c647bounds : List (ℕ × ℕ) := [(14992,2221),(15428,2278),(15896,2344),(16440,2414),(17044,2498),(17732,2590),(18540,2694),(19120,2771),(19344,2803),(19504,2831),(19936,2887),(20400,2951),(20948,3020),(21544,3101),(22240,3189),(22988,3292),(23884,3403),(24792,3523)]
def c647tree : CapTree := (.slab .leaf .leaf)
theorem c647 : PaidIndex 25 647 := by
  have sub : c647bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c647bounds.Sublist Caps97u4.bounds)
  exact c647tree.paid (domain := p97.wheel) (blocks := c647bounds) (fun c h => Caps97u4.sound c (sub h)) 25 647 (by decide +kernel)
def c648bounds : List (ℕ × ℕ) := [(14496,2153),(14868,2204),(15280,2260),(15760,2323),(16304,2396),(16908,2479),(17620,2571),(18440,2679),(18456,2683),(18720,2719),(18840,2734),(19260,2791),(19688,2853),(20172,2917),(20724,2988),(21344,3070),(22012,3162),(22756,3261),(23628,3371),(23968,3413)]
def c648tree : CapTree := (.slab .leaf .leaf)
theorem c648 : PaidIndex 25 648 := by
  have sub : c648bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c648bounds.Sublist Caps97u4.bounds)
  exact c648tree.paid (domain := p97.wheel) (blocks := c648bounds) (fun c h => Caps97u4.sound c (sub h)) 25 648 (by decide +kernel)
def c649bounds : List (ℕ × ℕ) := [(14052,2090),(14432,2142),(14848,2199),(15316,2263),(15844,2335),(16440,2414),(17124,2506),(17840,2604),(17904,2610),(18116,2638),(18192,2650),(18592,2702),(18988,2761),(19452,2820),(19948,2889),(20504,2963),(21148,3045),(21872,3141),(22680,3249),(23176,3314)]
def c649tree : CapTree := (.slab .leaf .leaf)
theorem c649 : PaidIndex 25 649 := by
  have sub : c649bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c649bounds.Sublist Caps97u4.bounds)
  exact c649tree.paid (domain := p97.wheel) (blocks := c649bounds) (fun c h => Caps97u4.sound c (sub h)) 25 649 (by decide +kernel)
def c650bounds : List (ℕ × ℕ) := [(13624,2030),(14000,2082),(14420,2139),(14860,2203),(15380,2271),(15936,2350),(16596,2435),(17280,2526),(17360,2536),(17532,2562),(17640,2573),(18028,2626),(18480,2684),(18928,2751),(19440,2818),(20024,2894),(20632,2981),(21360,3071),(22164,3179),(22408,3211)]
def c650tree : CapTree := (.slab .leaf .leaf)
theorem c650 : PaidIndex 25 650 := by
  have sub : c650bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c650bounds.Sublist Caps97u4.bounds)
  exact c650tree.paid (domain := p97.wheel) (blocks := c650bounds) (fun c h => Caps97u4.sound c (sub h)) 25 650 (by decide +kernel)
def c651bounds : List (ℕ × ℕ) := [(13160,1967),(13484,2011),(13860,2061),(14288,2119),(14732,2184),(15216,2251),(15780,2325),(16420,2412),(16652,2445),(16912,2480),(16968,2487),(17236,2519),(17584,2567),(17972,2619),(18428,2677),(18892,2745),(19416,2814),(19956,2891),(20580,2972),(21304,3065),(21668,3114)]
def c651tree : CapTree := (.slab .leaf .leaf)
theorem c651 : PaidIndex 25 651 := by
  have sub : c651bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c651bounds.Sublist Caps97u4.bounds)
  exact c651tree.paid (domain := p97.wheel) (blocks := c651bounds) (fun c h => Caps97u4.sound c (sub h)) 25 651 (by decide +kernel)
def c652bounds : List (ℕ × ℕ) := [(12744,1909),(13044,1952),(13380,1998),(13752,2050),(14188,2107),(14656,2173),(15168,2244),(15760,2323),(16104,2370),(16360,2404),(16420,2412),(16632,2442),(16924,2482),(17280,2526),(17668,2579),(18112,2637),(18604,2703),(19180,2777),(19772,2863),(20400,2951),(20948,3020)]
def c652tree : CapTree := (.slab .leaf .leaf)
theorem c652 : PaidIndex 25 652 := by
  have sub : c652bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c652bounds.Sublist Caps97u4.bounds)
  exact c652tree.paid (domain := p97.wheel) (blocks := c652bounds) (fun c h => Caps97u4.sound c (sub h)) 25 652 (by decide +kernel)
def c653bounds : List (ℕ × ℕ) := [(12508,1879),(12804,1916),(13116,1961),(13476,2009),(13872,2064),(14324,2125),(14796,2193),(15332,2266),(15828,2333),(15888,2342),(16044,2361),(16300,2395),(16580,2433),(16884,2475),(17240,2520),(17640,2573),(18096,2633),(18588,2701),(19160,2774),(19740,2859),(20256,2930)]
def c653tree : CapTree := (.slab .leaf .leaf)
theorem c653 : PaidIndex 25 653 := by
  have sub : c653bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c653bounds.Sublist Caps97u4.bounds)
  exact c653tree.paid (domain := p97.wheel) (blocks := c653bounds) (fun c h => Caps97u4.sound c (sub h)) 25 653 (by decide +kernel)
def c654bounds : List (ℕ × ℕ) := [(12340,1854),(12628,1896),(12956,1940),(13332,1990),(13744,2048),(14224,2112),(14736,2185),(15320,2264),(15588,2301),(15632,2306),(15828,2333),(16092,2369),(16408,2409),(16756,2456),(17136,2508),(17576,2565),(18068,2631),(18624,2705),(19228,2788),(19884,2877),(19916,2884)]
def c654tree : CapTree := (.slab .leaf .leaf)
theorem c654 : PaidIndex 25 654 := by
  have sub : c654bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c654bounds.Sublist Caps97u4.bounds)
  exact c654tree.paid (domain := p97.wheel) (blocks := c654bounds) (fun c h => Caps97u4.sound c (sub h)) 25 654 (by decide +kernel)
def c655bounds : List (ℕ × ℕ) := [(11940,1799),(12248,1838),(12560,1885),(12924,1933),(13324,1988),(13768,2051),(14288,2119),(14848,2199),(15052,2231),(15272,2258),(15376,2271),(15532,2291),(15800,2330),(16104,2370),(16440,2414),(16828,2466),(17264,2524),(17720,2589),(18268,2658),(18860,2740),(19488,2829),(19584,2840)]
def c655tree : CapTree := (.slab .leaf .leaf)
theorem c655 : PaidIndex 25 655 := by
  have sub : c655bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c655bounds.Sublist Caps97u4.bounds)
  exact c655tree.paid (domain := p97.wheel) (blocks := c655bounds) (fun c h => Caps97u4.sound c (sub h)) 25 655 (by decide +kernel)
def c656bounds : List (ℕ × ℕ) := [(11568,1748),(11824,1786),(12124,1826),(12472,1872),(12860,1926),(13312,1986),(13816,2056),(14376,2133),(14584,2166),(14796,2193),(14880,2206),(15012,2226),(15276,2259),(15576,2297),(15896,2344),(16260,2392),(16668,2447),(17136,2508),(17656,2578),(18260,2657),(18908,2748),(18936,2753)]
def c656tree : CapTree := (.slab .leaf .leaf)
theorem c656 : PaidIndex 25 656 := by
  have sub : c656bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c656bounds.Sublist Caps97u4.bounds)
  exact c656tree.paid (domain := p97.wheel) (blocks := c656bounds) (fun c h => Caps97u4.sound c (sub h)) 25 656 (by decide +kernel)
def c657bounds : List (ℕ × ℕ) := [(11184,1695),(11424,1728),(11688,1764),(12000,1806),(12340,1854),(12740,1907),(13172,1969),(13668,2036),(14112,2098),(14224,2112),(14324,2125),(14400,2137),(14524,2157),(14748,2187),(14992,2221),(15264,2256),(15576,2297),(15900,2345),(16268,2394),(16684,2450),(17188,2512),(17716,2588),(18308,2665)]
def c657tree : CapTree := (.slab .leaf .leaf)
theorem c657 : PaidIndex 25 657 := by
  have sub : c657bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c657bounds.Sublist Caps97u4.bounds)
  exact c657tree.paid (domain := p97.wheel) (blocks := c657bounds) (fun c h => Caps97u4.sound c (sub h)) 25 657 (by decide +kernel)
def c658bounds : List (ℕ × ℕ) := [(10840,1647),(11084,1681),(11360,1719),(11676,1762),(12048,1810),(12452,1869),(12908,1931),(13404,2002),(13684,2038),(13900,2068),(13936,2072),(14128,2101),(14388,2135),(14672,2174),(14944,2217),(15272,2258),(15672,2308),(16084,2368),(16560,2431),(17084,2503),(17688,2582),(17704,2586)]
def c658tree : CapTree := (.slab .leaf .leaf)
theorem c658 : PaidIndex 25 658 := by
  have sub : c658bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c658bounds.Sublist Caps97u4.bounds)
  exact c658tree.paid (domain := p97.wheel) (blocks := c658bounds) (fun c h => Caps97u4.sound c (sub h)) 25 658 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨635, c635⟩,⟨636, c636⟩,⟨637, c637⟩,⟨638, c638⟩,⟨639, c639⟩,⟨640, c640⟩,⟨641, c641⟩,⟨642, c642⟩,⟨643, c643⟩,⟨644, c644⟩,⟨645, c645⟩,⟨646, c646⟩,⟨647, c647⟩,⟨648, c648⟩,⟨649, c649⟩,⟨650, c650⟩,⟨651, c651⟩,⟨652, c652⟩,⟨653, c653⟩,⟨654, c654⟩,⟨655, c655⟩,⟨656, c656⟩,⟨657, c657⟩,⟨658, c658⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c659bounds : List (ℕ × ℕ) := [(10520,1600),(10768,1636),(11056,1675),(11368,1720),(11708,1768),(12104,1821),(12528,1883),(13028,1949),(13232,1978),(13440,2005),(13484,2011),(13680,2037),(13948,2073),(14236,2114),(14536,2158),(14860,2203),(15216,2251),(15632,2306),(16092,2369),(16616,2439),(17116,2506)]
def c659tree : CapTree := (.slab .leaf .leaf)
theorem c659 : PaidIndex 25 659 := by
  have sub : c659bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c659bounds.Sublist Caps97u4.bounds)
  exact c659tree.paid (domain := p97.wheel) (blocks := c659bounds) (fun c h => Caps97u4.sound c (sub h)) 25 659 (by decide +kernel)
def c660bounds : List (ℕ × ℕ) := [(10176,1554),(10428,1587),(10712,1626),(11008,1670),(11340,1716),(11708,1768),(12124,1826),(12604,1890),(12812,1918),(13020,1947),(13052,1953),(13232,1978),(13480,2010),(13744,2048),(14032,2088),(14368,2132),(14724,2183),(15096,2237),(15556,2294),(16052,2364),(16552,2430)]
def c660tree : CapTree := (.slab .leaf .leaf)
theorem c660 : PaidIndex 25 660 := by
  have sub : c660bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c660bounds.Sublist Caps97u4.bounds)
  exact c660tree.paid (domain := p97.wheel) (blocks := c660bounds) (fun c h => Caps97u4.sound c (sub h)) 25 660 (by decide +kernel)
def c661bounds : List (ℕ × ℕ) := [(9888,1509),(10108,1546),(10376,1580),(10680,1621),(11008,1670),(11372,1721),(11760,1777),(12252,1839),(12392,1861),(12572,1888),(12628,1896),(12780,1915),(13020,1947),(13292,1983),(13584,2023),(13908,2069),(14288,2119),(14684,2177),(15096,2237),(15584,2300),(16004,2357)]
def c661tree : CapTree := (.slab .leaf .leaf)
theorem c661 : PaidIndex 25 661 := by
  have sub : c661bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c661bounds.Sublist Caps97u4.bounds)
  exact c661tree.paid (domain := p97.wheel) (blocks := c661bounds) (fun c h => Caps97u4.sound c (sub h)) 25 661 (by decide +kernel)
def c662bounds : List (ℕ × ℕ) := [(9528,1463),(9744,1490),(9972,1525),(10228,1560),(10520,1600),(10836,1645),(11188,1696),(11580,1750),(11976,1803),(12052,1812),(12124,1826),(12220,1835),(12300,1848),(12488,1875),(12696,1904),(12944,1936),(13192,1974),(13484,2011),(13816,2056),(14188,2107),(14568,2163),(14992,2221),(15472,2286)]
def c662tree : CapTree := (.slab .leaf .leaf)
theorem c662 : PaidIndex 25 662 := by
  have sub : c662bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c662bounds.Sublist Caps97u4.bounds)
  exact c662tree.paid (domain := p97.wheel) (blocks := c662bounds) (fun c h => Caps97u4.sound c (sub h)) 25 662 (by decide +kernel)
def c663bounds : List (ℕ × ℕ) := [(9248,1424),(9456,1454),(9728,1487),(10000,1530),(10328,1572),(10696,1624),(11088,1682),(11536,1744),(11600,1753),(11760,1777),(11828,1787),(11952,1802),(12196,1831),(12452,1869),(12740,1907),(13044,1952),(13380,1998),(13752,2050),(14188,2107),(14672,2174),(14960,2219)]
def c663tree : CapTree := (.slab .leaf .leaf)
theorem c663 : PaidIndex 25 663 := by
  have sub : c663bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c663bounds.Sublist Caps97u4.bounds)
  exact c663tree.paid (domain := p97.wheel) (blocks := c663bounds) (fun c h => Caps97u4.sound c (sub h)) 25 663 (by decide +kernel)
def c664bounds : List (ℕ × ℕ) := [(8932,1379),(9092,1404),(9288,1430),(9508,1460),(9768,1494),(10056,1536),(10380,1581),(10740,1632),(11132,1689),(11196,1697),(11328,1715),(11444,1733),(11464,1736),(11616,1756),(11768,1780),(11976,1803),(12224,1835),(12480,1873),(12760,1912),(13080,1955),(13424,2004),(13820,2057),(14260,2118),(14464,2148)]
def c664tree : CapTree := (.slab .leaf .leaf)
theorem c664 : PaidIndex 25 664 := by
  have sub : c664bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c664bounds.Sublist Caps97u4.bounds)
  exact c664tree.paid (domain := p97.wheel) (blocks := c664bounds) (fun c h => Caps97u4.sound c (sub h)) 25 664 (by decide +kernel)
def c665bounds : List (ℕ × ℕ) := [(8692,1342),(8904,1374),(9124,1407),(9368,1442),(9688,1481),(10008,1531),(10388,1582),(10820,1642),(10852,1650),(11032,1671),(11076,1680),(11204,1699),(11400,1725),(11616,1756),(11860,1789),(12152,1827),(12472,1872),(12824,1921),(13200,1975),(13652,2033),(13988,2080)]
def c665tree : CapTree := (.slab .leaf .leaf)
theorem c665 : PaidIndex 25 665 := by
  have sub : c665bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c665bounds.Sublist Caps97u4.bounds)
  exact c665tree.paid (domain := p97.wheel) (blocks := c665bounds) (fun c h => Caps97u4.sound c (sub h)) 25 665 (by decide +kernel)
def c666bounds : List (ℕ × ℕ) := [(8400,1302),(8608,1329),(8824,1362),(9036,1396),(9288,1430),(9588,1470),(9944,1517),(10348,1574),(10516,1599),(10680,1621),(10720,1629),(10840,1647),(11040,1672),(11232,1702),(11440,1732),(11688,1764),(11952,1802),(12276,1843),(12616,1893),(13012,1946),(13452,2007),(13524,2017)]
def c666tree : CapTree := (.slab .leaf .leaf)
theorem c666 : PaidIndex 25 666 := by
  have sub : c666bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c666bounds.Sublist Caps97u4.bounds)
  exact c666tree.paid (domain := p97.wheel) (blocks := c666bounds) (fun c h => Caps97u4.sound c (sub h)) 25 666 (by decide +kernel)
def c667bounds : List (ℕ × ℕ) := [(8132,1266),(8324,1292),(8540,1323),(8796,1357),(9060,1397),(9352,1440),(9716,1486),(10100,1544),(10176,1554),(10356,1576),(10372,1579),(10568,1604),(10768,1636),(10980,1666),(11208,1700),(11464,1736),(11740,1775),(12084,1818),(12464,1871),(12904,1930),(13076,1955)]
def c667tree : CapTree := (.slab .leaf .leaf)
theorem c667 : PaidIndex 25 667 := by
  have sub : c667bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c667bounds.Sublist Caps97u4.bounds)
  exact c667tree.paid (domain := p97.wheel) (blocks := c667bounds) (fun c h => Caps97u4.sound c (sub h)) 25 667 (by decide +kernel)
def c668bounds : List (ℕ × ℕ) := [(7888,1228),(8064,1255),(8248,1283),(8476,1312),(8724,1347),(8980,1388),(9272,1428),(9632,1475),(9848,1505),(9972,1525),(10012,1532),(10040,1535),(10108,1546),(10284,1567),(10472,1594),(10692,1623),(10904,1657),(11136,1690),(11412,1726),(11716,1769),(12076,1816),(12472,1872),(12644,1897)]
def c668tree : CapTree := (.slab .leaf .leaf)
theorem c668 : PaidIndex 25 668 := by
  have sub : c668bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c668bounds.Sublist Caps97u4.bounds)
  exact c668tree.paid (domain := p97.wheel) (blocks := c668bounds) (fun c h => Caps97u4.sound c (sub h)) 25 668 (by decide +kernel)
def c669bounds : List (ℕ × ℕ) := [(7760,1209),(7940,1235),(8116,1263),(8320,1291),(8544,1324),(8820,1360),(9092,1404),(9412,1447),(9688,1481),(9716,1486),(9816,1502),(9960,1521),(10100,1544),(10276,1566),(10460,1593),(10680,1621),(10900,1656),(11136,1690),(11416,1727),(11720,1770),(12080,1817),(12224,1835)]
def c669tree : CapTree := (.slab .leaf .leaf)
theorem c669 : PaidIndex 25 669 := by
  have sub : c669bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c669bounds.Sublist Caps97u4.bounds)
  exact c669tree.paid (domain := p97.wheel) (blocks := c669bounds) (fun c h => Caps97u4.sound c (sub h)) 25 669 (by decide +kernel)
def c670bounds : List (ℕ × ℕ) := [(7620,1189),(7780,1213),(7956,1238),(8132,1266),(8332,1294),(8572,1326),(8832,1364),(9100,1405),(9420,1448),(9484,1457),(9556,1467),(9592,1471),(9728,1487),(9880,1508),(10012,1532),(10152,1551),(10348,1574),(10572,1605),(10780,1639),(11040,1672),(11300,1712),(11584,1752),(11928,1796),(12020,1808)]
def c670tree : CapTree := (.slab .leaf .leaf)
theorem c670 : PaidIndex 25 670 := by
  have sub : c670bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c670bounds.Sublist Caps97u4.bounds)
  exact c670tree.paid (domain := p97.wheel) (blocks := c670bounds) (fun c h => Caps97u4.sound c (sub h)) 25 670 (by decide +kernel)
def c671bounds : List (ℕ × ℕ) := [(7348,1157),(7500,1173),(7676,1199),(7880,1227),(8080,1259),(8320,1291),(8612,1330),(8912,1376),(9196,1416),(9248,1424),(9300,1432),(9400,1445),(9420,1448),(9560,1467),(9736,1489),(9940,1516),(10120,1548),(10356,1576),(10624,1613),(10896,1655),(11196,1697),(11536,1744),(11820,1784)]
def c671tree : CapTree := (.slab .leaf .leaf)
theorem c671 : PaidIndex 25 671 := by
  have sub : c671bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c671bounds.Sublist Caps97u4.bounds)
  exact c671tree.paid (domain := p97.wheel) (blocks := c671bounds) (fun c h => Caps97u4.sound c (sub h)) 25 671 (by decide +kernel)
def c672bounds : List (ℕ × ℕ) := [(7132,1124),(7264,1143),(7416,1165),(7620,1189),(7844,1222),(8076,1257),(8336,1295),(8664,1337),(8908,1375),(8984,1389),(9000,1392),(9096,1405),(9120,1406),(9256,1425),(9408,1446),(9588,1470),(9792,1498),(10000,1530),(10236,1562),(10516,1599),(10824,1643),(11136,1690),(11428,1730)]
def c672tree : CapTree := (.slab .leaf .leaf)
theorem c672 : PaidIndex 25 672 := by
  have sub : c672bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c672bounds.Sublist Caps97u4.bounds)
  exact c672tree.paid (domain := p97.wheel) (blocks := c672bounds) (fun c h => Caps97u4.sound c (sub h)) 25 672 (by decide +kernel)
def c673bounds : List (ℕ × ℕ) := [(6928,1092),(7076,1114),(7232,1138),(7404,1163),(7620,1189),(7864,1225),(8120,1264),(8408,1305),(8628,1334),(8752,1352),(8804,1359),(8872,1371),(8988,1390),(9128,1408),(9288,1430),(9464,1455),(9700,1483),(9952,1519),(10220,1559),(10532,1601),(10852,1650),(11052,1674)]
def c673tree : CapTree := (.slab .leaf .leaf)
theorem c673 : PaidIndex 25 673 := by
  have sub : c673bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c673bounds.Sublist Caps97u4.bounds)
  exact c673tree.paid (domain := p97.wheel) (blocks := c673bounds) (fun c h => Caps97u4.sound c (sub h)) 25 673 (by decide +kernel)
def c674bounds : List (ℕ × ℕ) := [(6696,1060),(6844,1079),(6996,1103),(7152,1127),(7320,1151),(7528,1179),(7780,1213),(8052,1254),(8332,1294),(8344,1297),(8444,1308),(8520,1319),(8572,1326),(8720,1346),(8864,1369),(9000,1392),(9160,1413),(9336,1438),(9552,1466),(9808,1500),(10080,1540),(10408,1583),(10684,1623)]
def c674tree : CapTree := (.slab .leaf .leaf)
theorem c674 : PaidIndex 25 674 := by
  have sub : c674bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c674bounds.Sublist Caps97u4.bounds)
  exact c674tree.paid (domain := p97.wheel) (blocks := c674bounds) (fun c h => Caps97u4.sound c (sub h)) 25 674 (by decide +kernel)
def c675bounds : List (ℕ × ℕ) := [(6512,1030),(6648,1053),(6808,1075),(6984,1101),(7180,1130),(7392,1161),(7660,1196),(7960,1239),(8076,1257),(8188,1273),(8244,1283),(8304,1290),(8448,1309),(8616,1331),(8800,1358),(8976,1387),(9168,1415),(9404,1445),(9692,1482),(9984,1528),(10332,1573)]
def c675tree : CapTree := (.slab .leaf .leaf)
theorem c675 : PaidIndex 25 675 := by
  have sub : c675bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c675bounds.Sublist Caps97u4.bounds)
  exact c675tree.paid (domain := p97.wheel) (blocks := c675bounds) (fun c h => Caps97u4.sound c (sub h)) 25 675 (by decide +kernel)
def c676bounds : List (ℕ × ℕ) := [(6284,999),(6416,1017),(6556,1037),(6724,1061),(6892,1088),(7080,1115),(7284,1146),(7528,1179),(7804,1217),(7828,1218),(7908,1231),(7980,1242),(8020,1247),(8124,1265),(8236,1281),(8380,1299),(8532,1321),(8712,1345),(8904,1374),(9092,1404),(9320,1434),(9588,1470),(9900,1511),(9988,1529)]
def c676tree : CapTree := (.slab .leaf .leaf)
theorem c676 : PaidIndex 25 676 := by
  have sub : c676bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c676bounds.Sublist Caps97u4.bounds)
  exact c676tree.paid (domain := p97.wheel) (blocks := c676bounds) (fun c h => Caps97u4.sound c (sub h)) 25 676 (by decide +kernel)
def c677bounds : List (ℕ × ℕ) := [(6096,970),(6224,990),(6380,1011),(6552,1036),(6740,1064),(6936,1093),(7148,1126),(7392,1161),(7576,1182),(7676,1199),(7692,1200),(7720,1206),(7788,1214),(7920,1232),(8048,1253),(8188,1273),(8336,1295),(8520,1319),(8724,1347),(8944,1380),(9168,1415),(9436,1451),(9660,1479)]
def c677tree : CapTree := (.slab .leaf .leaf)
theorem c677 : PaidIndex 25 677 := by
  have sub : c677bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c677bounds.Sublist Caps97u4.bounds)
  exact c677tree.paid (domain := p97.wheel) (blocks := c677bounds) (fun c h => Caps97u4.sound c (sub h)) 25 677 (by decide +kernel)
def c678bounds : List (ℕ × ℕ) := [(5916,943),(6044,964),(6192,985),(6360,1009),(6552,1036),(6760,1068),(6988,1102),(7236,1139),(7300,1148),(7360,1159),(7468,1169),(7472,1170),(7600,1186),(7728,1207),(7880,1227),(8040,1251),(8208,1277),(8400,1302),(8628,1334),(8868,1370),(9128,1408),(9340,1439)]
def c678tree : CapTree := (.slab .leaf .leaf)
theorem c678 : PaidIndex 25 678 := by
  have sub : c678bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c678bounds.Sublist Caps97u4.bounds)
  exact c678tree.paid (domain := p97.wheel) (blocks := c678bounds) (fun c h => Caps97u4.sound c (sub h)) 25 678 (by decide +kernel)
def c679bounds : List (ℕ × ℕ) := [(5728,914),(5840,934),(5988,952),(6128,976),(6284,999),(6468,1024),(6652,1054),(6876,1084),(7056,1111),(7112,1121),(7180,1130),(7232,1138),(7256,1141),(7324,1153),(7404,1163),(7512,1176),(7648,1193),(7800,1215),(7960,1239),(8120,1264),(8304,1290),(8520,1319),(8760,1353),(9000,1392),(9028,1395)]
def c679tree : CapTree := (.slab .leaf .leaf)
theorem c679 : PaidIndex 25 679 := by
  have sub : c679bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c679bounds.Sublist Caps97u4.bounds)
  exact c679tree.paid (domain := p97.wheel) (blocks := c679bounds) (fun c h => Caps97u4.sound c (sub h)) 25 679 (by decide +kernel)
def c680bounds : List (ℕ × ℕ) := [(5524,888),(5640,903),(5764,922),(5916,943),(6060,967),(6232,991),(6424,1019),(6640,1051),(6844,1079),(6880,1086),(6916,1091),(6988,1102),(6996,1103),(7076,1114),(7156,1128),(7240,1140),(7332,1154),(7468,1169),(7620,1189),(7788,1214),(7972,1241),(8176,1271),(8400,1302),(8672,1339),(8732,1349)]
def c680tree : CapTree := (.slab .leaf .leaf)
theorem c680 : PaidIndex 25 680 := by
  have sub : c680bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c680bounds.Sublist Caps97u4.bounds)
  exact c680tree.paid (domain := p97.wheel) (blocks := c680bounds) (fun c h => Caps97u4.sound c (sub h)) 25 680 (by decide +kernel)
def c681bounds : List (ℕ × ℕ) := [(5364,865),(5484,883),(5640,903),(5812,928),(6008,957),(6220,989),(6468,1024),(6640,1051),(6744,1065),(6772,1069),(6864,1082),(6984,1101),(7108,1120),(7240,1140),(7392,1161),(7600,1186),(7832,1219),(8072,1256),(8336,1295),(8440,1308)]
def c681tree : CapTree := (.slab .leaf .leaf)
theorem c681 : PaidIndex 25 681 := by
  have sub : c681bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c681bounds.Sublist Caps97u4.bounds)
  exact c681tree.paid (domain := p97.wheel) (blocks := c681bounds) (fun c h => Caps97u4.sound c (sub h)) 25 681 (by decide +kernel)
def c682bounds : List (ℕ × ℕ) := [(5188,840),(5292,856),(5396,873),(5532,889),(5720,912),(5916,943),(6128,976),(6380,1011),(6424,1019),(6516,1031),(6552,1036),(6612,1047),(6736,1063),(6864,1082),(6996,1103),(7132,1124),(7284,1146),(7488,1171),(7704,1202),(7956,1238),(8164,1270)]
def c682tree : CapTree := (.slab .leaf .leaf)
theorem c682 : PaidIndex 25 682 := by
  have sub : c682bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c682bounds.Sublist Caps97u4.bounds)
  exact c682tree.paid (domain := p97.wheel) (blocks := c682bounds) (fun c h => Caps97u4.sound c (sub h)) 25 682 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨659, c659⟩,⟨660, c660⟩,⟨661, c661⟩,⟨662, c662⟩,⟨663, c663⟩,⟨664, c664⟩,⟨665, c665⟩,⟨666, c666⟩,⟨667, c667⟩,⟨668, c668⟩,⟨669, c669⟩,⟨670, c670⟩,⟨671, c671⟩,⟨672, c672⟩,⟨673, c673⟩,⟨674, c674⟩,⟨675, c675⟩,⟨676, c676⟩,⟨677, c677⟩,⟨678, c678⟩,⟨679, c679⟩,⟨680, c680⟩,⟨681, c681⟩,⟨682, c682⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c683bounds : List (ℕ × ℕ) := [(5020,816),(5128,830),(5256,848),(5376,869),(5532,889),(5732,915),(5956,948),(6192,985),(6216,988),(6300,1001),(6344,1007),(6408,1015),(6516,1031),(6636,1050),(6772,1069),(6916,1091),(7076,1114),(7240,1140),(7428,1166),(7668,1197),(7892,1229)]
def c683tree : CapTree := (.slab .leaf .leaf)
theorem c683 : PaidIndex 25 683 := by
  have sub : c683bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c683bounds.Sublist Caps97u4.bounds)
  exact c683tree.paid (domain := p97.wheel) (blocks := c683bounds) (fun c h => Caps97u4.sound c (sub h)) 25 683 (by decide +kernel)
def c684bounds : List (ℕ × ℕ) := [(4864,791),(4964,805),(5060,821),(5176,837),(5292,856),(5420,876),(5596,897),(5804,926),(6008,957),(6024,960),(6092,969),(6136,977),(6172,982),(6268,995),(6380,1011),(6500,1029),(6624,1048),(6760,1068),(6908,1090),(7076,1114),(7256,1141),(7480,1170),(7632,1192)]
def c684tree : CapTree := (.slab .leaf .leaf)
theorem c684 : PaidIndex 25 684 := by
  have sub : c684bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c684bounds.Sublist Caps97u4.bounds)
  exact c684tree.paid (domain := p97.wheel) (blocks := c684bounds) (fun c h => Caps97u4.sound c (sub h)) 25 684 (by decide +kernel)
def c685bounds : List (ℕ × ℕ) := [(4792,778),(4896,793),(4996,810),(5116,827),(5248,847),(5376,869),(5532,889),(5736,916),(5908,942),(5940,945),(5992,953),(6052,966),(6128,976),(6216,988),(6312,1003),(6420,1018),(6540,1034),(6668,1055),(6808,1075),(6972,1098),(7144,1125),(7320,1151),(7380,1161)]
def c685tree : CapTree := (.slab .leaf .leaf)
theorem c685 : PaidIndex 25 685 := by
  have sub : c685bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c685bounds.Sublist Caps97u4.bounds)
  exact c685tree.paid (domain := p97.wheel) (blocks := c685bounds) (fun c h => Caps97u4.sound c (sub h)) 25 685 (by decide +kernel)
def c686bounds : List (ℕ × ℕ) := [(4728,769),(4828,785),(4948,802),(5064,822),(5192,841),(5344,862),(5524,888),(5748,918),(5824,930),(5844,935),(5916,943),(6012,958),(6104,973),(6216,988),(6336,1006),(6480,1026),(6628,1049),(6792,1073),(6976,1099),(7168,1129),(7256,1141)]
def c686tree : CapTree := (.slab .leaf .leaf)
theorem c686 : PaidIndex 25 686 := by
  have sub : c686bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c686bounds.Sublist Caps97u4.bounds)
  exact c686tree.paid (domain := p97.wheel) (blocks := c686bounds) (fun c h => Caps97u4.sound c (sub h)) 25 686 (by decide +kernel)
def c687bounds : List (ℕ × ℕ) := [(4568,745),(4652,759),(4748,773),(4844,789),(4964,805),(5108,825),(5256,848),(5396,873),(5592,896),(5612,900),(5676,908),(5748,918),(5752,919),(5824,930),(5916,943),(6012,958),(6104,973),(6216,988),(6336,1006),(6480,1026),(6628,1049),(6792,1073),(6976,1099),(7132,1124)]
def c687tree : CapTree := (.slab .leaf .leaf)
theorem c687 : PaidIndex 25 687 := by
  have sub : c687bounds ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : c687bounds.Sublist Caps97u4.bounds)
  exact c687tree.paid (domain := p97.wheel) (blocks := c687bounds) (fun c h => Caps97u4.sound c (sub h)) 25 687 (by decide +kernel)
def c688bounds : List (ℕ × ℕ) := [(4436,720),(4566,738),(4712,759),(4860,783),(5026,808),(5228,836),(5450,869),(5468,872),(5561,883),(5598,886),(5730,907),(5876,928),(6026,952),(6210,976),(6416,1006),(6640,1040),(6872,1076),(6896,1081)]
def c688tree : CapTree := (.slab .leaf .leaf)
theorem c688 : PaidIndex 25 688 := by
  have sub : c688bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c688bounds.Sublist Caps97u1.bounds)
  exact c688tree.paid (domain := p97.wheel) (blocks := c688bounds) (fun c h => Caps97u1.sound c (sub h)) 25 688 (by decide +kernel)
def c689bounds : List (ℕ × ℕ) := [(4340,703),(4470,726),(4632,747),(4800,775),(4984,803),(5192,833),(5296,848),(5381,862),(5402,863),(5546,880),(5716,904),(5886,931),(6082,959),(6312,991),(6560,1029),(6668,1047)]
def c689tree : CapTree := (.slab .leaf .leaf)
theorem c689 : PaidIndex 25 689 := by
  have sub : c689bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c689bounds.Sublist Caps97u1.bounds)
  exact c689tree.paid (domain := p97.wheel) (blocks := c689bounds) (fun c h => Caps97u1.sound c (sub h)) 25 689 (by decide +kernel)
def c690bounds : List (ℕ × ℕ) := [(4200,682),(4340,703),(4482,727),(4643,750),(4806,777),(5004,805),(5126,822),(5208,835),(5228,836),(5328,853),(5450,869),(5616,889),(5768,916),(5964,941),(6188,973),(6440,1010),(6447,1012)]
def c690tree : CapTree := (.slab .leaf .leaf)
theorem c690 : PaidIndex 25 690 := by
  have sub : c690bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c690bounds.Sublist Caps97u1.bounds)
  exact c690tree.paid (domain := p97.wheel) (blocks := c690bounds) (fun c h => Caps97u1.sound c (sub h)) 25 690 (by decide +kernel)
def c691bounds : List (ℕ × ℕ) := [(3966,647),(3972,649),(3976,651),(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5190,832),(5312,851),(5466,871),(5664,896),(5880,929),(6114,964),(6234,979)]
def c691tree : CapTree := .leaf
theorem c691 : PaidIndex 25 691 := by
  have sub : c691bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c691bounds.Sublist Caps97u1.bounds)
  exact c691tree.paid (domain := p97.wheel) (blocks := c691bounds) (fun c h => Caps97u1.sound c (sub h)) 25 691 (by decide +kernel)
def c692bounds : List (ℕ × ℕ) := [(3842,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5880,929),(6027,953)]
def c692tree : CapTree := .leaf
theorem c692 : PaidIndex 25 692 := by
  have sub : c692bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c692bounds.Sublist Caps97u1.bounds)
  exact c692tree.paid (domain := p97.wheel) (blocks := c692bounds) (fun c h => Caps97u1.sound c (sub h)) 25 692 (by decide +kernel)
def c693bounds : List (ℕ × ℕ) := [(3820,626),(3962,646),(4104,670),(4276,694),(4442,723),(4643,750),(4646,752),(4720,763),(4734,765),(4838,780),(4956,797),(5082,816),(5234,837),(5396,862),(5616,889),(5828,924)]
def c693tree : CapTree := (.slab .leaf .leaf)
theorem c693 : PaidIndex 25 693 := by
  have sub : c693bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c693bounds.Sublist Caps97u1.bounds)
  exact c693tree.paid (domain := p97.wheel) (blocks := c693bounds) (fun c h => Caps97u1.sound c (sub h)) 25 693 (by decide +kernel)
def c694bounds : List (ℕ × ℕ) := [(3680,606),(3792,622),(3924,641),(4052,663),(4208,685),(4382,711),(4494,728),(4567,739),(4580,740),(4656,754),(4742,767),(4842,781),(4958,798),(5090,817),(5250,839),(5424,865),(5635,893)]
def c694tree : CapTree := (.slab .leaf .leaf)
theorem c694 : PaidIndex 25 694 := by
  have sub : c694bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c694bounds.Sublist Caps97u1.bounds)
  exact c694tree.paid (domain := p97.wheel) (blocks := c694bounds) (fun c h => Caps97u1.sound c (sub h)) 25 694 (by decide +kernel)
def c695bounds : List (ℕ × ℕ) := [(3572,590),(3684,607),(3820,626),(3972,649),(4142,675),(4340,703),(4366,708),(4420,717),(4436,720),(4536,734),(4643,750),(4746,768),(4878,785),(5012,807),(5180,829),(5364,857),(5448,869)]
def c695tree : CapTree := (.slab .leaf .leaf)
theorem c695 : PaidIndex 25 695 := by
  have sub : c695bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c695bounds.Sublist Caps97u1.bounds)
  exact c695tree.paid (domain := p97.wheel) (blocks := c695bounds) (fun c h => Caps97u1.sound c (sub h)) 25 695 (by decide +kernel)
def c696bounds : List (ℕ × ℕ) := [(3456,573),(3566,589),(3700,608),(3872,631),(4036,660),(4230,687),(4238,688),(4277,695),(4334,702),(4436,720),(4552,737),(4686,756),(4806,777),(4958,798),(5130,823),(5268,843)]
def c696tree : CapTree := (.slab .leaf .leaf)
theorem c696 : PaidIndex 25 696 := by
  have sub : c696bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c696bounds.Sublist Caps97u1.bounds)
  exact c696tree.paid (domain := p97.wheel) (blocks := c696bounds) (fun c h => Caps97u1.sound c (sub h)) 25 696 (by decide +kernel)
def c697bounds : List (ℕ × ℕ) := [(3347,556),(3444,571),(3558,588),(3684,607),(3842,629),(4010,655),(4070,666),(4139,675),(4160,677),(4254,692),(4360,707),(4458,725),(4584,741),(4716,762),(4866,784),(5032,809),(5094,818)]
def c697tree : CapTree := (.slab .leaf .leaf)
theorem c697 : PaidIndex 25 697 := by
  have sub : c697bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c697bounds.Sublist Caps97u1.bounds)
  exact c697tree.paid (domain := p97.wheel) (blocks := c697bounds) (fun c h => Caps97u1.sound c (sub h)) 25 697 (by decide +kernel)
def c698bounds : List (ℕ × ℕ) := [(3246,541),(3347,556),(3456,573),(3578,592),(3736,613),(3920,640),(3966,647),(4006,655),(4044,662),(4142,675),(4254,692),(4380,710),(4504,731),(4646,752),(4802,776),(4925,793)]
def c698tree : CapTree := (.slab .leaf .leaf)
theorem c698 : PaidIndex 25 698 := by
  have sub : c698bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c698bounds.Sublist Caps97u1.bounds)
  exact c698tree.paid (domain := p97.wheel) (blocks := c698bounds) (fun c h => Caps97u1.sound c (sub h)) 25 698 (by decide +kernel)
def c699bounds : List (ℕ × ℕ) := [(3150,524),(3240,540),(3347,556),(3458,574),(3586,593),(3750,615),(3834,627),(3876,632),(3924,641),(4016,656),(4106,671),(4230,687),(4360,707),(4496,729),(4646,752),(4762,770)]
def c699tree : CapTree := (.slab .leaf .leaf)
theorem c699 : PaidIndex 25 699 := by
  have sub : c699bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c699bounds.Sublist Caps97u1.bounds)
  exact c699tree.paid (domain := p97.wheel) (blocks := c699bounds) (fun c h => Caps97u1.sound c (sub h)) 25 699 (by decide +kernel)
def c700bounds : List (ℕ × ℕ) := [(3054,508),(3150,524),(3246,541),(3347,556),(3462,575),(3612,594),(3684,607),(3751,616),(3752,616),(3840,628),(3932,642),(4026,658),(4126,674),(4246,690),(4380,710),(4512,733),(4604,742)]
def c700tree : CapTree := (.slab .leaf .leaf)
theorem c700 : PaidIndex 25 700 := by
  have sub : c700bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c700bounds.Sublist Caps97u1.bounds)
  exact c700tree.paid (domain := p97.wheel) (blocks := c700bounds) (fun c h => Caps97u1.sound c (sub h)) 25 700 (by decide +kernel)
def c701bounds : List (ℕ × ℕ) := [(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4452,724)]
def c701tree : CapTree := .leaf
theorem c701 : PaidIndex 25 701 := by
  have sub : c701bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c701bounds.Sublist Caps97u1.bounds)
  exact c701tree.paid (domain := p97.wheel) (blocks := c701bounds) (fun c h => Caps97u1.sound c (sub h)) 25 701 (by decide +kernel)
def c702bounds : List (ℕ × ℕ) := [(2880,482),(2892,484),(2910,486),(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4377,710)]
def c702tree : CapTree := .leaf
theorem c702 : PaidIndex 25 702 := by
  have sub : c702bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c702bounds.Sublist Caps97u1.bounds)
  exact c702tree.paid (domain := p97.wheel) (blocks := c702bounds) (fun c h => Caps97u1.sound c (sub h)) 25 702 (by decide +kernel)
def c703bounds : List (ℕ × ℕ) := [(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3766,617),(3894,635),(4020,657),(4164,678),(4304,697)]
def c703tree : CapTree := .leaf
theorem c703 : PaidIndex 25 703 := by
  have sub : c703bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c703bounds.Sublist Caps97u1.bounds)
  exact c703tree.paid (domain := p97.wheel) (blocks := c703bounds) (fun c h => Caps97u1.sound c (sub h)) 25 703 (by decide +kernel)
def c704bounds : List (ℕ × ℕ) := [(2774,467),(2874,481),(2990,499),(3126,519),(3260,542),(3347,556),(3400,565),(3410,566),(3504,577),(3586,593),(3680,606),(3792,622),(3924,641),(4060,664),(4162,678)]
def c704tree : CapTree := (.slab .leaf .leaf)
theorem c704 : PaidIndex 25 704 := by
  have sub : c704bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c704bounds.Sublist Caps97u1.bounds)
  exact c704tree.paid (domain := p97.wheel) (blocks := c704bounds) (fun c h => Caps97u1.sound c (sub h)) 25 704 (by decide +kernel)
def c705bounds : List (ℕ × ℕ) := [(2686,454),(2780,468),(2906,485),(3048,507),(3180,531),(3246,541),(3290,548),(3332,552),(3410,566),(3512,579),(3630,597),(3766,617),(3920,640),(4024,658)]
def c705tree : CapTree := (.slab .leaf .leaf)
theorem c705 : PaidIndex 25 705 := by
  have sub : c705bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c705bounds.Sublist Caps97u1.bounds)
  exact c705tree.paid (domain := p97.wheel) (blocks := c705bounds) (fun c h => Caps97u1.sound c (sub h)) 25 705 (by decide +kernel)
def c706bounds : List (ℕ × ℕ) := [(2536,431),(2556,433),(2586,437),(2604,442),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3891,635)]
def c706tree : CapTree := .leaf
theorem c706 : PaidIndex 25 706 := by
  have sub : c706bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c706bounds.Sublist Caps97u1.bounds)
  exact c706tree.paid (domain := p97.wheel) (blocks := c706bounds) (fun c h => Caps97u1.sound c (sub h)) 25 706 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨683, c683⟩,⟨684, c684⟩,⟨685, c685⟩,⟨686, c686⟩,⟨687, c687⟩,⟨688, c688⟩,⟨689, c689⟩,⟨690, c690⟩,⟨691, c691⟩,⟨692, c692⟩,⟨693, c693⟩,⟨694, c694⟩,⟨695, c695⟩,⟨696, c696⟩,⟨697, c697⟩,⟨698, c698⟩,⟨699, c699⟩,⟨700, c700⟩,⟨701, c701⟩,⟨702, c702⟩,⟨703, c703⟩,⟨704, c704⟩,⟨705, c705⟩,⟨706, c706⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c707bounds : List (ℕ × ℕ) := [(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3762,617)]
def c707tree : CapTree := .leaf
theorem c707 : PaidIndex 25 707 := by
  have sub : c707bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c707bounds.Sublist Caps97u1.bounds)
  exact c707tree.paid (domain := p97.wheel) (blocks := c707bounds) (fun c h => Caps97u1.sound c (sub h)) 25 707 (by decide +kernel)
def c708bounds : List (ℕ × ℕ) := [(2380,404),(2406,407),(2440,411),(2466,417),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3638,599)]
def c708tree : CapTree := .leaf
theorem c708 : PaidIndex 25 708 := by
  have sub : c708bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c708bounds.Sublist Caps97u1.bounds)
  exact c708tree.paid (domain := p97.wheel) (blocks := c708bounds) (fun c h => Caps97u1.sound c (sub h)) 25 708 (by decide +kernel)
def c709bounds : List (ℕ × ℕ) := [(2318,393),(2336,397),(2360,400),(2380,404),(2410,408),(2450,413),(2483,420),(2496,425),(2506,427),(2528,429),(2556,433),(2590,438),(2618,444),(2644,448),(2680,453),(2716,459),(2762,465),(2816,473),(2880,482),(2952,493),(3034,506),(3131,520),(3212,536),(3320,550),(3428,569),(3517,581)]
def c709tree : CapTree := .leaf
theorem c709 : PaidIndex 25 709 := by
  have sub : c709bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c709bounds.Sublist Caps97u1.bounds)
  exact c709tree.paid (domain := p97.wheel) (blocks := c709bounds) (fun c h => Caps97u1.sound c (sub h)) 25 709 (by decide +kernel)
def c710bounds : List (ℕ × ℕ) := [(2238,382),(2256,385),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2880,482),(2982,496),(3086,513),(3180,531),(3290,548),(3401,566)]
def c710tree : CapTree := .leaf
theorem c710 : PaidIndex 25 710 := by
  have sub : c710bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c710bounds.Sublist Caps97u1.bounds)
  exact c710tree.paid (domain := p97.wheel) (blocks := c710bounds) (fun c h => Caps97u1.sound c (sub h)) 25 710 (by decide +kernel)
def c711bounds : List (ℕ × ℕ) := [(2220,380),(2312,392),(2410,408),(2502,426),(2604,442),(2650,450),(2694,456),(2702,457),(2750,464),(2816,473),(2906,485),(2994,500),(3102,515),(3204,534),(3288,547)]
def c711tree : CapTree := (.slab .leaf .leaf)
theorem c711 : PaidIndex 25 711 := by
  have sub : c711bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c711bounds.Sublist Caps97u1.bounds)
  exact c711tree.paid (domain := p97.wheel) (blocks := c711bounds) (fun c h => Caps97u1.sound c (sub h)) 25 711 (by decide +kernel)
def c712bounds : List (ℕ × ℕ) := [(2148,369),(2226,381),(2326,395),(2450,413),(2568,435),(2586,437),(2615,444),(2640,447),(2694,456),(2772,466),(2846,479),(2948,492),(3066,510),(3170,530),(3179,531)]
def c712tree : CapTree := (.slab .leaf .leaf)
theorem c712 : PaidIndex 25 712 := by
  have sub : c712bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c712bounds.Sublist Caps97u1.bounds)
  exact c712tree.paid (domain := p97.wheel) (blocks := c712bounds) (fun c h => Caps97u1.sound c (sub h)) 25 712 (by decide +kernel)
def c713bounds : List (ℕ × ℕ) := [(2076,360),(2160,371),(2260,386),(2380,404),(2496,425),(2502,426),(2531,430),(2568,435),(2640,447),(2716,459),(2816,473),(2940,490),(3074,512)]
def c713tree : CapTree := (.slab .leaf .leaf)
theorem c713 : PaidIndex 25 713 := by
  have sub : c713bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c713bounds.Sublist Caps97u1.bounds)
  exact c713tree.paid (domain := p97.wheel) (blocks := c713bounds) (fun c h => Caps97u1.sound c (sub h)) 25 713 (by decide +kernel)
def c714bounds : List (ℕ × ℕ) := [(2004,349),(2064,358),(2148,369),(2252,384),(2376,403),(2449,413),(2450,413),(2506,427),(2586,437),(2670,451),(2762,465),(2874,481),(2972,495)]
def c714tree : CapTree := (.slab .leaf .leaf)
theorem c714 : PaidIndex 25 714 := by
  have sub : c714bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c714bounds.Sublist Caps97u1.bounds)
  exact c714tree.paid (domain := p97.wheel) (blocks := c714bounds) (fun c h => Caps97u1.sound c (sub h)) 25 714 (by decide +kernel)
def c715bounds : List (ℕ × ℕ) := [(1958,340),(2020,352),(2102,363),(2198,378),(2326,395),(2366,401),(2370,402),(2454,414),(2528,429),(2604,442),(2694,456),(2808,472),(2874,481)]
def c715tree : CapTree := (.slab .leaf .leaf)
theorem c715 : PaidIndex 25 715 := by
  have sub : c715bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c715bounds.Sublist Caps97u1.bounds)
  exact c715tree.paid (domain := p97.wheel) (blocks := c715bounds) (fun c h => Caps97u1.sound c (sub h)) 25 715 (by decide +kernel)
def c716bounds : List (ℕ × ℕ) := [(1890,329),(1958,340),(2020,352),(2102,363),(2198,378),(2288,389),(2294,390),(2366,401),(2456,415),(2532,430),(2618,444),(2716,459),(2779,468)]
def c716tree : CapTree := (.slab .leaf .leaf)
theorem c716 : PaidIndex 25 716 := by
  have sub : c716bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c716bounds.Sublist Caps97u1.bounds)
  exact c716tree.paid (domain := p97.wheel) (blocks := c716bounds) (fun c h => Caps97u1.sound c (sub h)) 25 716 (by decide +kernel)
def c717bounds : List (ℕ × ℕ) := [(1854,324),(1902,333),(1966,342),(2024,353),(2116,364),(2220,380),(2238,382),(2312,392),(2386,405),(2476,418),(2562,434),(2646,449),(2687,455)]
def c717tree : CapTree := (.slab .leaf .leaf)
theorem c717 : PaidIndex 25 717 := by
  have sub : c717bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c717bounds.Sublist Caps97u1.bounds)
  exact c717tree.paid (domain := p97.wheel) (blocks := c717bounds) (fun c h => Caps97u1.sound c (sub h)) 25 717 (by decide +kernel)
def c718bounds : List (ℕ × ℕ) := [(1824,319),(1882,328),(1944,338),(2004,349),(2076,360),(2172,373),(2183,375),(2190,376),(2252,384),(2326,395),(2406,407),(2484,422),(2568,435),(2642,448)]
def c718tree : CapTree := (.slab .leaf .leaf)
theorem c718 : PaidIndex 25 718 := by
  have sub : c718bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c718bounds.Sublist Caps97u1.bounds)
  exact c718tree.paid (domain := p97.wheel) (blocks := c718bounds) (fun c h => Caps97u1.sound c (sub h)) 25 718 (by decide +kernel)
def c719bounds : List (ℕ × ℕ) := [(1772,310),(1824,319),(1890,329),(1962,341),(2024,353),(2120,365),(2148,369),(2168,372),(2226,381),(2310,391),(2390,406),(2483,420),(2582,436),(2598,440)]
def c719tree : CapTree := (.slab .leaf .leaf)
theorem c719 : PaidIndex 25 719 := by
  have sub : c719bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c719bounds.Sublist Caps97u1.bounds)
  exact c719tree.paid (domain := p97.wheel) (blocks := c719bounds) (fun c h => Caps97u1.sound c (sub h)) 25 719 (by decide +kernel)
def c720bounds : List (ℕ × ℕ) := [(1726,301),(1782,312),(1832,322),(1896,331),(1966,342),(2034,354),(2036,355),(2064,358),(2079,361),(2102,363),(2154,370),(2202,379),(2274,387),(2360,400),(2456,415),(2512,428)]
def c720tree : CapTree := (.slab .leaf .leaf)
theorem c720 : PaidIndex 25 720 := by
  have sub : c720bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c720bounds.Sublist Caps97u1.bounds)
  exact c720tree.paid (domain := p97.wheel) (blocks := c720bounds) (fun c h => Caps97u1.sound c (sub h)) 25 720 (by decide +kernel)
def c721bounds : List (ℕ × ℕ) := [(1672,292),(1734,303),(1802,314),(1876,327),(1958,340),(1982,344),(2010,350),(2012,351),(2036,355),(2076,360),(2132,367),(2194,377),(2274,387),(2370,402),(2429,409)]
def c721tree : CapTree := (.slab .leaf .leaf)
theorem c721 : PaidIndex 25 721 := by
  have sub : c721bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c721bounds.Sublist Caps97u1.bounds)
  exact c721tree.paid (domain := p97.wheel) (blocks := c721bounds) (fun c h => Caps97u1.sound c (sub h)) 25 721 (by decide +kernel)
def c722bounds : List (ℕ × ℕ) := [(1606,284),(1672,292),(1742,304),(1812,316),(1890,329),(1902,333),(1940,337),(1947,339),(1970,343),(2004,349),(2036,355),(2076,360),(2132,367),(2194,377),(2284,388),(2348,399)]
def c722tree : CapTree := (.slab .leaf .leaf)
theorem c722 : PaidIndex 25 722 := by
  have sub : c722bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c722bounds.Sublist Caps97u1.bounds)
  exact c722tree.paid (domain := p97.wheel) (blocks := c722bounds) (fun c h => Caps97u1.sound c (sub h)) 25 722 (by decide +kernel)
def c723bounds : List (ℕ × ℕ) := [(1552,275),(1590,282),(1650,289),(1722,300),(1784,313),(1850,323),(1854,324),(1882,328),(1884,329),(1902,333),(1940,337),(1982,344),(2016,351),(2060,357),(2120,365),(2190,376),(2271,387)]
def c723tree : CapTree := (.slab .leaf .leaf)
theorem c723 : PaidIndex 25 723 := by
  have sub : c723bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c723bounds.Sublist Caps97u1.bounds)
  exact c723tree.paid (domain := p97.wheel) (blocks := c723bounds) (fun c h => Caps97u1.sound c (sub h)) 25 723 (by decide +kernel)
def c724bounds : List (ℕ × ℕ) := [(1500,262),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2050,356),(2126,366),(2195,378)]
def c724tree : CapTree := .leaf
theorem c724 : PaidIndex 25 724 := by
  have sub : c724bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c724bounds.Sublist Caps97u1.bounds)
  exact c724tree.paid (domain := p97.wheel) (blocks := c724bounds) (fun c h => Caps97u1.sound c (sub h)) 25 724 (by decide +kernel)
def c725bounds : List (ℕ × ℕ) := [(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2123,366)]
def c725tree : CapTree := .leaf
theorem c725 : PaidIndex 25 725 := by
  have sub : c725bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c725bounds.Sublist Caps97u1.bounds)
  exact c725tree.paid (domain := p97.wheel) (blocks := c725bounds) (fun c h => Caps97u1.sound c (sub h)) 25 725 (by decide +kernel)
def c726bounds : List (ℕ × ℕ) := [(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1566,277),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2052,357)]
def c726tree : CapTree := .leaf
theorem c726 : PaidIndex 25 726 := by
  have sub : c726bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c726bounds.Sublist Caps97u1.bounds)
  exact c726tree.paid (domain := p97.wheel) (blocks := c726bounds) (fun c h => Caps97u1.sound c (sub h)) 25 726 (by decide +kernel)
def c727bounds : List (ℕ × ℕ) := [(1364,239),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1984,345)]
def c727tree : CapTree := .leaf
theorem c727 : PaidIndex 25 727 := by
  have sub : c727bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c727bounds.Sublist Caps97u1.bounds)
  exact c727tree.paid (domain := p97.wheel) (blocks := c727bounds) (fun c h => Caps97u1.sound c (sub h)) 25 727 (by decide +kernel)
def c728bounds : List (ℕ × ℕ) := [(1322,231),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1919,334)]
def c728tree : CapTree := .leaf
theorem c728 : PaidIndex 25 728 := by
  have sub : c728bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c728bounds.Sublist Caps97u1.bounds)
  exact c728tree.paid (domain := p97.wheel) (blocks := c728bounds) (fun c h => Caps97u1.sound c (sub h)) 25 728 (by decide +kernel)
def c729bounds : List (ℕ × ℕ) := [(1278,224),(1314,229),(1356,236),(1392,243),(1436,250),(1482,258),(1530,266),(1552,275),(1572,279),(1590,282),(1610,285),(1650,289),(1692,296),(1742,304),(1784,313),(1828,320),(1855,325)]
def c729tree : CapTree := .leaf
theorem c729 : PaidIndex 25 729 := by
  have sub : c729bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c729bounds.Sublist Caps97u1.bounds)
  exact c729tree.paid (domain := p97.wheel) (blocks := c729bounds) (fun c h => Caps97u1.sound c (sub h)) 25 729 (by decide +kernel)
def c730bounds : List (ℕ × ℕ) := [(1238,218),(1268,223),(1304,228),(1346,235),(1386,242),(1430,249),(1476,257),(1530,266),(1552,275),(1572,279),(1602,283),(1636,288),(1682,294),(1734,303),(1782,312),(1794,314)]
def c730tree : CapTree := .leaf
theorem c730 : PaidIndex 25 730 := by
  have sub : c730bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c730bounds.Sublist Caps97u1.bounds)
  exact c730tree.paid (domain := p97.wheel) (blocks := c730bounds) (fun c h => Caps97u1.sound c (sub h)) 25 730 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨707, c707⟩,⟨708, c708⟩,⟨709, c709⟩,⟨710, c710⟩,⟨711, c711⟩,⟨712, c712⟩,⟨713, c713⟩,⟨714, c714⟩,⟨715, c715⟩,⟨716, c716⟩,⟨717, c717⟩,⟨718, c718⟩,⟨719, c719⟩,⟨720, c720⟩,⟨721, c721⟩,⟨722, c722⟩,⟨723, c723⟩,⟨724, c724⟩,⟨725, c725⟩,⟨726, c726⟩,⟨727, c727⟩,⟨728, c728⟩,⟨729, c729⟩,⟨730, c730⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c731bounds : List (ℕ × ℕ) := [(1200,211),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1488,259),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1734,303)]
def c731tree : CapTree := .leaf
theorem c731 : PaidIndex 25 731 := by
  have sub : c731bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c731bounds.Sublist Caps97u1.bounds)
  exact c731tree.paid (domain := p97.wheel) (blocks := c731bounds) (fun c h => Caps97u1.sound c (sub h)) 25 731 (by decide +kernel)
def c732bounds : List (ℕ × ℕ) := [(1164,205),(1194,210),(1220,215),(1254,220),(1286,226),(1332,232),(1370,240),(1412,247),(1456,253),(1500,262),(1535,267),(1566,277),(1590,282),(1630,287),(1677,293)]
def c732tree : CapTree := .leaf
theorem c732 : PaidIndex 25 732 := by
  have sub : c732bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c732bounds.Sublist Caps97u1.bounds)
  exact c732tree.paid (domain := p97.wheel) (blocks := c732bounds) (fun c h => Caps97u1.sound c (sub h)) 25 732 (by decide +kernel)
def c733bounds : List (ℕ × ℕ) := [(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1622,286)]
def c733tree : CapTree := .leaf
theorem c733 : PaidIndex 25 733 := by
  have sub : c733bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c733bounds.Sublist Caps97u1.bounds)
  exact c733tree.paid (domain := p97.wheel) (blocks := c733bounds) (fun c h => Caps97u1.sound c (sub h)) 25 733 (by decide +kernel)
def c734bounds : List (ℕ × ℕ) := [(1124,199),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1430,249),(1488,259),(1535,267),(1568,278),(1595,283)]
def c734tree : CapTree := .leaf
theorem c734 : PaidIndex 25 734 := by
  have sub : c734bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c734bounds.Sublist Caps97u1.bounds)
  exact c734tree.paid (domain := p97.wheel) (blocks := c734bounds) (fun c h => Caps97u1.sound c (sub h)) 25 734 (by decide +kernel)
def c735bounds : List (ℕ × ℕ) := [(1084,192),(1110,196),(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1568,278)]
def c735tree : CapTree := .leaf
theorem c735 : PaidIndex 25 735 := by
  have sub : c735bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c735bounds.Sublist Caps97u1.bounds)
  exact c735tree.paid (domain := p97.wheel) (blocks := c735bounds) (fun c h => Caps97u1.sound c (sub h)) 25 735 (by decide +kernel)
def c736bounds : List (ℕ × ℕ) := [(1050,187),(1070,190),(1098,194),(1124,199),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1362,237),(1412,247),(1470,256),(1516,265)]
def c736tree : CapTree := .leaf
theorem c736 : PaidIndex 25 736 := by
  have sub : c736bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c736bounds.Sublist Caps97u1.bounds)
  exact c736tree.paid (domain := p97.wheel) (blocks := c736bounds) (fun c h => Caps97u1.sound c (sub h)) 25 736 (by decide +kernel)
def c737bounds : List (ℕ × ℕ) := [(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1466,256)]
def c737tree : CapTree := .leaf
theorem c737 : PaidIndex 25 737 := by
  have sub : c737bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c737bounds.Sublist Caps97u1.bounds)
  exact c737tree.paid (domain := p97.wheel) (blocks := c737bounds) (fun c h => Caps97u1.sound c (sub h)) 25 737 (by decide +kernel)
def c738bounds : List (ℕ × ℕ) := [(990,176),(1010,180),(1022,183),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1417,248)]
def c738tree : CapTree := .leaf
theorem c738 : PaidIndex 25 738 := by
  have sub : c738bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c738bounds.Sublist Caps97u1.bounds)
  exact c738tree.paid (domain := p97.wheel) (blocks := c738bounds) (fun c h => Caps97u1.sound c (sub h)) 25 738 (by decide +kernel)
def c739bounds : List (ℕ × ℕ) := [(960,171),(980,175),(998,178),(1020,182),(1046,186),(1070,190),(1106,195),(1134,201),(1180,207),(1220,215),(1266,222),(1322,231),(1370,240)]
def c739tree : CapTree := .leaf
theorem c739 : PaidIndex 25 739 := by
  have sub : c739bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c739bounds.Sublist Caps97u1.bounds)
  exact c739tree.paid (domain := p97.wheel) (blocks := c739bounds) (fun c h => Caps97u1.sound c (sub h)) 25 739 (by decide +kernel)
def c740bounds : List (ℕ × ℕ) := [(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1325,232)]
def c740tree : CapTree := .leaf
theorem c740 : PaidIndex 25 740 := by
  have sub : c740bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c740bounds.Sublist Caps97u1.bounds)
  exact c740tree.paid (domain := p97.wheel) (blocks := c740bounds) (fun c h => Caps97u1.sound c (sub h)) 25 740 (by decide +kernel)
def c741bounds : List (ℕ × ℕ) := [(890,161),(902,163),(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1281,225)]
def c741tree : CapTree := .leaf
theorem c741 : PaidIndex 25 741 := by
  have sub : c741bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps97u1.bounds)
  exact c741tree.paid (domain := p97.wheel) (blocks := c741bounds) (fun c h => Caps97u1.sound c (sub h)) 25 741 (by decide +kernel)
def c742bounds : List (ℕ × ℕ) := [(860,156),(872,158),(886,160),(902,163),(930,166),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1186,208),(1238,218),(1239,219)]
def c742tree : CapTree := .leaf
theorem c742 : PaidIndex 25 742 := by
  have sub : c742bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps97u1.bounds)
  exact c742tree.paid (domain := p97.wheel) (blocks := c742bounds) (fun c h => Caps97u1.sound c (sub h)) 25 742 (by decide +kernel)
def c743bounds : List (ℕ × ℕ) := [(838,152),(848,154),(860,156),(872,158),(890,161),(908,164),(932,167),(966,172),(998,178),(1026,184),(1068,189),(1116,197),(1172,206),(1198,211)]
def c743tree : CapTree := .leaf
theorem c743 : PaidIndex 25 743 := by
  have sub : c743bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps97u1.bounds)
  exact c743tree.paid (domain := p97.wheel) (blocks := c743bounds) (fun c h => Caps97u1.sound c (sub h)) 25 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1158,205)]
def c744tree : CapTree := .leaf
theorem c744 : PaidIndex 25 744 := by
  have sub : c744bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps97u1.bounds)
  exact c744tree.paid (domain := p97.wheel) (blocks := c744bounds) (fun c h => Caps97u1.sound c (sub h)) 25 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1120,198)]
def c745tree : CapTree := .leaf
theorem c745 : PaidIndex 25 745 := by
  have sub : c745bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps97u1.bounds)
  exact c745tree.paid (domain := p97.wheel) (blocks := c745bounds) (fun c h => Caps97u1.sound c (sub h)) 25 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(762,139),(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1083,192)]
def c746tree : CapTree := .leaf
theorem c746 : PaidIndex 25 746 := by
  have sub : c746bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps97u1.bounds)
  exact c746tree.paid (domain := p97.wheel) (blocks := c746bounds) (fun c h => Caps97u1.sound c (sub h)) 25 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1047,187)]
def c747tree : CapTree := .leaf
theorem c747 : PaidIndex 25 747 := by
  have sub : c747bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps97u1.bounds)
  exact c747tree.paid (domain := p97.wheel) (blocks := c747bounds) (fun c h => Caps97u1.sound c (sub h)) 25 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1012,181)]
def c748tree : CapTree := .leaf
theorem c748 : PaidIndex 25 748 := by
  have sub : c748bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps97u1.bounds)
  exact c748tree.paid (domain := p97.wheel) (blocks := c748bounds) (fun c h => Caps97u1.sound c (sub h)) 25 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(792,144),(810,147),(818,150),(838,152),(860,156),(886,160),(912,165),(952,170),(979,175)]
def c749tree : CapTree := .leaf
theorem c749 : PaidIndex 25 749 := by
  have sub : c749bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps97u1.bounds)
  exact c749tree.paid (domain := p97.wheel) (blocks := c749bounds) (fun c h => Caps97u1.sound c (sub h)) 25 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(770,141),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(932,167),(962,172)]
def c750tree : CapTree := .leaf
theorem c750 : PaidIndex 25 750 := by
  have sub : c750bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps97u1.bounds)
  exact c750tree.paid (domain := p97.wheel) (blocks := c750bounds) (fun c h => Caps97u1.sound c (sub h)) 25 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(946,170)]
def c751tree : CapTree := .leaf
theorem c751 : PaidIndex 25 751 := by
  have sub : c751bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps97u1.bounds)
  exact c751tree.paid (domain := p97.wheel) (blocks := c751bounds) (fun c h => Caps97u1.sound c (sub h)) 25 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(915,166)]
def c752tree : CapTree := .leaf
theorem c752 : PaidIndex 25 752 := by
  have sub : c752bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps97u1.bounds)
  exact c752tree.paid (domain := p97.wheel) (blocks := c752bounds) (fun c h => Caps97u1.sound c (sub h)) 25 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(885,160)]
def c753tree : CapTree := .leaf
theorem c753 : PaidIndex 25 753 := by
  have sub : c753bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps97u1.bounds)
  exact c753tree.paid (domain := p97.wheel) (blocks := c753bounds) (fun c h => Caps97u1.sound c (sub h)) 25 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(856,156)]
def c754tree : CapTree := .leaf
theorem c754 : PaidIndex 25 754 := by
  have sub : c754bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps97u1.bounds)
  exact c754tree.paid (domain := p97.wheel) (blocks := c754bounds) (fun c h => Caps97u1.sound c (sub h)) 25 754 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨731, c731⟩,⟨732, c732⟩,⟨733, c733⟩,⟨734, c734⟩,⟨735, c735⟩,⟨736, c736⟩,⟨737, c737⟩,⟨738, c738⟩,⟨739, c739⟩,⟨740, c740⟩,⟨741, c741⟩,⟨742, c742⟩,⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c755bounds : List (ℕ × ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(827,151)]
def c755tree : CapTree := .leaf
theorem c755 : PaidIndex 25 755 := by
  have sub : c755bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps97u1.bounds)
  exact c755tree.paid (domain := p97.wheel) (blocks := c755bounds) (fun c h => Caps97u1.sound c (sub h)) 25 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(800,145)]
def c756tree : CapTree := .leaf
theorem c756 : PaidIndex 25 756 := by
  have sub : c756bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps97u1.bounds)
  exact c756tree.paid (domain := p97.wheel) (blocks := c756bounds) (fun c h => Caps97u1.sound c (sub h)) 25 756 (by decide +kernel)
def c757bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(773,142)]
def c757tree : CapTree := .leaf
theorem c757 : PaidIndex 25 757 := by
  have sub : c757bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps97u1.bounds)
  exact c757tree.paid (domain := p97.wheel) (blocks := c757bounds) (fun c h => Caps97u1.sound c (sub h)) 25 757 (by decide +kernel)
def c758bounds : List (ℕ × ℕ) := [(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(748,137)]
def c758tree : CapTree := .leaf
theorem c758 : PaidIndex 25 758 := by
  have sub : c758bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps97u1.bounds)
  exact c758tree.paid (domain := p97.wheel) (blocks := c758bounds) (fun c h => Caps97u1.sound c (sub h)) 25 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(723,133)]
def c759tree : CapTree := .leaf
theorem c759 : PaidIndex 25 759 := by
  have sub : c759bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps97u1.bounds)
  exact c759tree.paid (domain := p97.wheel) (blocks := c759bounds) (fun c h => Caps97u1.sound c (sub h)) 25 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(699,129)]
def c760tree : CapTree := .leaf
theorem c760 : PaidIndex 25 760 := by
  have sub : c760bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps97u1.bounds)
  exact c760tree.paid (domain := p97.wheel) (blocks := c760bounds) (fun c h => Caps97u1.sound c (sub h)) 25 760 (by decide +kernel)
def c761bounds : List (ℕ × ℕ) := [(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(676,125)]
def c761tree : CapTree := .leaf
theorem c761 : PaidIndex 25 761 := by
  have sub : c761bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps97u1.bounds)
  exact c761tree.paid (domain := p97.wheel) (blocks := c761bounds) (fun c h => Caps97u1.sound c (sub h)) 25 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(654,121)]
def c762tree : CapTree := .leaf
theorem c762 : PaidIndex 25 762 := by
  have sub : c762bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps97u1.bounds)
  exact c762tree.paid (domain := p97.wheel) (blocks := c762bounds) (fun c h => Caps97u1.sound c (sub h)) 25 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(632,117)]
def c763tree : CapTree := .leaf
theorem c763 : PaidIndex 25 763 := by
  have sub : c763bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps97u1.bounds)
  exact c763tree.paid (domain := p97.wheel) (blocks := c763bounds) (fun c h => Caps97u1.sound c (sub h)) 25 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(611,114)]
def c764tree : CapTree := .leaf
theorem c764 : PaidIndex 25 764 := by
  have sub : c764bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps97u1.bounds)
  exact c764tree.paid (domain := p97.wheel) (blocks := c764bounds) (fun c h => Caps97u1.sound c (sub h)) 25 764 (by decide +kernel)
def c765bounds : List (ℕ × ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(591,110)]
def c765tree : CapTree := .leaf
theorem c765 : PaidIndex 25 765 := by
  have sub : c765bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps97u1.bounds)
  exact c765tree.paid (domain := p97.wheel) (blocks := c765bounds) (fun c h => Caps97u1.sound c (sub h)) 25 765 (by decide +kernel)
def c766bounds : List (ℕ × ℕ) := [(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(581,109)]
def c766tree : CapTree := .leaf
theorem c766 : PaidIndex 25 766 := by
  have sub : c766bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps97u1.bounds)
  exact c766tree.paid (domain := p97.wheel) (blocks := c766bounds) (fun c h => Caps97u1.sound c (sub h)) 25 766 (by decide +kernel)
def c767bounds : List (ℕ × ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(571,108)]
def c767tree : CapTree := .leaf
theorem c767 : PaidIndex 25 767 := by
  have sub : c767bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps97u1.bounds)
  exact c767tree.paid (domain := p97.wheel) (blocks := c767bounds) (fun c h => Caps97u1.sound c (sub h)) 25 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(552,103)]
def c768tree : CapTree := .leaf
theorem c768 : PaidIndex 25 768 := by
  have sub : c768bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps97u1.bounds)
  exact c768tree.paid (domain := p97.wheel) (blocks := c768bounds) (fun c h => Caps97u1.sound c (sub h)) 25 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(534,100)]
def c769tree : CapTree := .leaf
theorem c769 : PaidIndex 25 769 := by
  have sub : c769bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps97u1.bounds)
  exact c769tree.paid (domain := p97.wheel) (blocks := c769bounds) (fun c h => Caps97u1.sound c (sub h)) 25 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(516,97)]
def c770tree : CapTree := .leaf
theorem c770 : PaidIndex 25 770 := by
  have sub : c770bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps97u1.bounds)
  exact c770tree.paid (domain := p97.wheel) (blocks := c770bounds) (fun c h => Caps97u1.sound c (sub h)) 25 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(499,94)]
def c771tree : CapTree := .leaf
theorem c771 : PaidIndex 25 771 := by
  have sub : c771bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps97u1.bounds)
  exact c771tree.paid (domain := p97.wheel) (blocks := c771bounds) (fun c h => Caps97u1.sound c (sub h)) 25 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(483,93)]
def c772tree : CapTree := .leaf
theorem c772 : PaidIndex 25 772 := by
  have sub : c772bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps97u1.bounds)
  exact c772tree.paid (domain := p97.wheel) (blocks := c772bounds) (fun c h => Caps97u1.sound c (sub h)) 25 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(467,89)]
def c773tree : CapTree := .leaf
theorem c773 : PaidIndex 25 773 := by
  have sub : c773bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps97u1.bounds)
  exact c773tree.paid (domain := p97.wheel) (blocks := c773bounds) (fun c h => Caps97u1.sound c (sub h)) 25 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(410,78),(422,80),(438,83),(450,86),(451,87)]
def c774tree : CapTree := .leaf
theorem c774 : PaidIndex 25 774 := by
  have sub : c774bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps97u1.bounds)
  exact c774tree.paid (domain := p97.wheel) (blocks := c774bounds) (fun c h => Caps97u1.sound c (sub h)) 25 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(390,74),(398,77),(410,78),(426,81),(437,83)]
def c775tree : CapTree := .leaf
theorem c775 : PaidIndex 25 775 := by
  have sub : c775bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps97u1.bounds)
  exact c775tree.paid (domain := p97.wheel) (blocks := c775bounds) (fun c h => Caps97u1.sound c (sub h)) 25 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(410,78),(422,80)]
def c776tree : CapTree := .leaf
theorem c776 : PaidIndex 25 776 := by
  have sub : c776bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps97u1.bounds)
  exact c776tree.paid (domain := p97.wheel) (blocks := c776bounds) (fun c h => Caps97u1.sound c (sub h)) 25 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(408,78)]
def c777tree : CapTree := .leaf
theorem c777 : PaidIndex 25 777 := by
  have sub : c777bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps97u1.bounds)
  exact c777tree.paid (domain := p97.wheel) (blocks := c777bounds) (fun c h => Caps97u1.sound c (sub h)) 25 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(362,69),(378,72),(395,76)]
def c778tree : CapTree := .leaf
theorem c778 : PaidIndex 25 778 := by
  have sub : c778bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps97u1.bounds)
  exact c778tree.paid (domain := p97.wheel) (blocks := c778bounds) (fun c h => Caps97u1.sound c (sub h)) 25 778 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨755, c755⟩,⟨756, c756⟩,⟨757, c757⟩,⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩,⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩,⟨765, c765⟩,⟨766, c766⟩,⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c779bounds : List (ℕ × ℕ) := [(288,57),(296,58),(304,60),(318,62),(336,65),(354,68),(378,72),(382,74)]
def c779tree : CapTree := .leaf
theorem c779 : PaidIndex 25 779 := by
  have sub : c779bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps97u1.bounds)
  exact c779tree.paid (domain := p97.wheel) (blocks := c779bounds) (fun c h => Caps97u1.sound c (sub h)) 25 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(369,71)]
def c780tree : CapTree := .leaf
theorem c780 : PaidIndex 25 780 := by
  have sub : c780bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps97u1.bounds)
  exact c780tree.paid (domain := p97.wheel) (blocks := c780bounds) (fun c h => Caps97u1.sound c (sub h)) 25 780 (by decide +kernel)
def c781bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(357,69)]
def c781tree : CapTree := .leaf
theorem c781 : PaidIndex 25 781 := by
  have sub : c781bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps97u1.bounds)
  exact c781tree.paid (domain := p97.wheel) (blocks := c781bounds) (fun c h => Caps97u1.sound c (sub h)) 25 781 (by decide +kernel)
def c782bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(351,68)]
def c782tree : CapTree := .leaf
theorem c782 : PaidIndex 25 782 := by
  have sub : c782bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps97u1.bounds)
  exact c782tree.paid (domain := p97.wheel) (blocks := c782bounds) (fun c h => Caps97u1.sound c (sub h)) 25 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(345,66)]
def c783tree : CapTree := .leaf
theorem c783 : PaidIndex 25 783 := by
  have sub : c783bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps97u1.bounds)
  exact c783tree.paid (domain := p97.wheel) (blocks := c783bounds) (fun c h => Caps97u1.sound c (sub h)) 25 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(334,65)]
def c784tree : CapTree := .leaf
theorem c784 : PaidIndex 25 784 := by
  have sub : c784bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps97u1.bounds)
  exact c784tree.paid (domain := p97.wheel) (blocks := c784bounds) (fun c h => Caps97u1.sound c (sub h)) 25 784 (by decide +kernel)
def c785bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(323,63)]
def c785tree : CapTree := .leaf
theorem c785 : PaidIndex 25 785 := by
  have sub : c785bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps97u1.bounds)
  exact c785tree.paid (domain := p97.wheel) (blocks := c785bounds) (fun c h => Caps97u1.sound c (sub h)) 25 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(310,61),(312,62)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 25 786 := by
  have sub : c786bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps97u1.bounds)
  exact c786tree.paid (domain := p97.wheel) (blocks := c786bounds) (fun c h => Caps97u1.sound c (sub h)) 25 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(266,53),(278,56),(296,58),(302,60)]
def c787tree : CapTree := .leaf
theorem c787 : PaidIndex 25 787 := by
  have sub : c787bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps97u1.bounds)
  exact c787tree.paid (domain := p97.wheel) (blocks := c787bounds) (fun c h => Caps97u1.sound c (sub h)) 25 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(278,56),(292,58)]
def c788tree : CapTree := .leaf
theorem c788 : PaidIndex 25 788 := by
  have sub : c788bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps97u1.bounds)
  exact c788tree.paid (domain := p97.wheel) (blocks := c788bounds) (fun c h => Caps97u1.sound c (sub h)) 25 788 (by decide +kernel)
def c789bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(282,57)]
def c789tree : CapTree := .leaf
theorem c789 : PaidIndex 25 789 := by
  have sub : c789bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps97u1.bounds)
  exact c789tree.paid (domain := p97.wheel) (blocks := c789bounds) (fun c h => Caps97u1.sound c (sub h)) 25 789 (by decide +kernel)
def c790bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(273,56)]
def c790tree : CapTree := .leaf
theorem c790 : PaidIndex 25 790 := by
  have sub : c790bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps97u1.bounds)
  exact c790tree.paid (domain := p97.wheel) (blocks := c790bounds) (fun c h => Caps97u1.sound c (sub h)) 25 790 (by decide +kernel)
def c791bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(264,53)]
def c791tree : CapTree := .leaf
theorem c791 : PaidIndex 25 791 := by
  have sub : c791bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps97u1.bounds)
  exact c791tree.paid (domain := p97.wheel) (blocks := c791bounds) (fun c h => Caps97u1.sound c (sub h)) 25 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(255,52)]
def c792tree : CapTree := .leaf
theorem c792 : PaidIndex 25 792 := by
  have sub : c792bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps97u1.bounds)
  exact c792tree.paid (domain := p97.wheel) (blocks := c792bounds) (fun c h => Caps97u1.sound c (sub h)) 25 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50)]
def c793tree : CapTree := .leaf
theorem c793 : PaidIndex 25 793 := by
  have sub : c793bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps97u1.bounds)
  exact c793tree.paid (domain := p97.wheel) (blocks := c793bounds) (fun c h => Caps97u1.sound c (sub h)) 25 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(238,48)]
def c794tree : CapTree := .leaf
theorem c794 : PaidIndex 25 794 := by
  have sub : c794bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps97u1.bounds)
  exact c794tree.paid (domain := p97.wheel) (blocks := c794bounds) (fun c h => Caps97u1.sound c (sub h)) 25 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47)]
def c795tree : CapTree := .leaf
theorem c795 : PaidIndex 25 795 := by
  have sub : c795bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps97u1.bounds)
  exact c795tree.paid (domain := p97.wheel) (blocks := c795bounds) (fun c h => Caps97u1.sound c (sub h)) 25 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(223,47)]
def c796tree : CapTree := .leaf
theorem c796 : PaidIndex 25 796 := by
  have sub : c796bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps97u1.bounds)
  exact c796tree.paid (domain := p97.wheel) (blocks := c796bounds) (fun c h => Caps97u1.sound c (sub h)) 25 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(216,45)]
def c797tree : CapTree := .leaf
theorem c797 : PaidIndex 25 797 := by
  have sub : c797bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps97u1.bounds)
  exact c797tree.paid (domain := p97.wheel) (blocks := c797bounds) (fun c h => Caps97u1.sound c (sub h)) 25 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(212,44)]
def c798tree : CapTree := .leaf
theorem c798 : PaidIndex 25 798 := by
  have sub : c798bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps97u1.bounds)
  exact c798tree.paid (domain := p97.wheel) (blocks := c798bounds) (fun c h => Caps97u1.sound c (sub h)) 25 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(208,43)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 25 799 := by
  have sub : c799bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps97u1.bounds)
  exact c799tree.paid (domain := p97.wheel) (blocks := c799bounds) (fun c h => Caps97u1.sound c (sub h)) 25 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(202,43)]
def c800tree : CapTree := .leaf
theorem c800 : PaidIndex 25 800 := by
  have sub : c800bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps97u1.bounds)
  exact c800tree.paid (domain := p97.wheel) (blocks := c800bounds) (fun c h => Caps97u1.sound c (sub h)) 25 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(195,41)]
def c801tree : CapTree := .leaf
theorem c801 : PaidIndex 25 801 := by
  have sub : c801bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps97u1.bounds)
  exact c801tree.paid (domain := p97.wheel) (blocks := c801bounds) (fun c h => Caps97u1.sound c (sub h)) 25 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(188,40)]
def c802tree : CapTree := .leaf
theorem c802 : PaidIndex 25 802 := by
  have sub : c802bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps97u1.bounds)
  exact c802tree.paid (domain := p97.wheel) (blocks := c802bounds) (fun c h => Caps97u1.sound c (sub h)) 25 802 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨779, c779⟩,⟨780, c780⟩,⟨781, c781⟩,⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩,⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩,⟨789, c789⟩,⟨790, c790⟩,⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow25Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c803bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(182,38)]
def c803tree : CapTree := .leaf
theorem c803 : PaidIndex 25 803 := by
  have sub : c803bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps97u1.bounds)
  exact c803tree.paid (domain := p97.wheel) (blocks := c803bounds) (fun c h => Caps97u1.sound c (sub h)) 25 803 (by decide +kernel)
def c804bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37)]
def c804tree : CapTree := .leaf
theorem c804 : PaidIndex 25 804 := by
  have sub : c804bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c804bounds.Sublist Caps97u1.bounds)
  exact c804tree.paid (domain := p97.wheel) (blocks := c804bounds) (fun c h => Caps97u1.sound c (sub h)) 25 804 (by decide +kernel)
def c805bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(170,37)]
def c805tree : CapTree := .leaf
theorem c805 : PaidIndex 25 805 := by
  have sub : c805bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c805bounds.Sublist Caps97u1.bounds)
  exact c805tree.paid (domain := p97.wheel) (blocks := c805bounds) (fun c h => Caps97u1.sound c (sub h)) 25 805 (by decide +kernel)
def c806bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(165,36)]
def c806tree : CapTree := .leaf
theorem c806 : PaidIndex 25 806 := by
  have sub : c806bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c806bounds.Sublist Caps97u1.bounds)
  exact c806tree.paid (domain := p97.wheel) (blocks := c806bounds) (fun c h => Caps97u1.sound c (sub h)) 25 806 (by decide +kernel)
def c807bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(159,35)]
def c807tree : CapTree := .leaf
theorem c807 : PaidIndex 25 807 := by
  have sub : c807bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c807bounds.Sublist Caps97u1.bounds)
  exact c807tree.paid (domain := p97.wheel) (blocks := c807bounds) (fun c h => Caps97u1.sound c (sub h)) 25 807 (by decide +kernel)
def c808bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(154,33)]
def c808tree : CapTree := .leaf
theorem c808 : PaidIndex 25 808 := by
  have sub : c808bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c808bounds.Sublist Caps97u1.bounds)
  exact c808tree.paid (domain := p97.wheel) (blocks := c808bounds) (fun c h => Caps97u1.sound c (sub h)) 25 808 (by decide +kernel)
def c809bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(149,32)]
def c809tree : CapTree := .leaf
theorem c809 : PaidIndex 25 809 := by
  have sub : c809bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c809bounds.Sublist Caps97u1.bounds)
  exact c809tree.paid (domain := p97.wheel) (blocks := c809bounds) (fun c h => Caps97u1.sound c (sub h)) 25 809 (by decide +kernel)
def c810bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(144,31)]
def c810tree : CapTree := .leaf
theorem c810 : PaidIndex 25 810 := by
  have sub : c810bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c810bounds.Sublist Caps97u1.bounds)
  exact c810tree.paid (domain := p97.wheel) (blocks := c810bounds) (fun c h => Caps97u1.sound c (sub h)) 25 810 (by decide +kernel)
def c811bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(139,30)]
def c811tree : CapTree := .leaf
theorem c811 : PaidIndex 25 811 := by
  have sub : c811bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c811bounds.Sublist Caps97u1.bounds)
  exact c811tree.paid (domain := p97.wheel) (blocks := c811bounds) (fun c h => Caps97u1.sound c (sub h)) 25 811 (by decide +kernel)
def c812bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(135,29)]
def c812tree : CapTree := .leaf
theorem c812 : PaidIndex 25 812 := by
  have sub : c812bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c812bounds.Sublist Caps97u1.bounds)
  exact c812tree.paid (domain := p97.wheel) (blocks := c812bounds) (fun c h => Caps97u1.sound c (sub h)) 25 812 (by decide +kernel)
def c813bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(130,28)]
def c813tree : CapTree := .leaf
theorem c813 : PaidIndex 25 813 := by
  have sub : c813bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c813bounds.Sublist Caps97u1.bounds)
  exact c813tree.paid (domain := p97.wheel) (blocks := c813bounds) (fun c h => Caps97u1.sound c (sub h)) 25 813 (by decide +kernel)
def c814bounds : List (ℕ × ℕ) := [(110,24),(120,26),(128,28)]
def c814tree : CapTree := .leaf
theorem c814 : PaidIndex 25 814 := by
  have sub : c814bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c814bounds.Sublist Caps97u1.bounds)
  exact c814tree.paid (domain := p97.wheel) (blocks := c814bounds) (fun c h => Caps97u1.sound c (sub h)) 25 814 (by decide +kernel)
def c815bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(126,27)]
def c815tree : CapTree := .leaf
theorem c815 : PaidIndex 25 815 := by
  have sub : c815bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c815bounds.Sublist Caps97u1.bounds)
  exact c815tree.paid (domain := p97.wheel) (blocks := c815bounds) (fun c h => Caps97u1.sound c (sub h)) 25 815 (by decide +kernel)
def c816bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(122,27)]
def c816tree : CapTree := .leaf
theorem c816 : PaidIndex 25 816 := by
  have sub : c816bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c816bounds.Sublist Caps97u1.bounds)
  exact c816tree.paid (domain := p97.wheel) (blocks := c816bounds) (fun c h => Caps97u1.sound c (sub h)) 25 816 (by decide +kernel)
def c817bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(118,26)]
def c817tree : CapTree := .leaf
theorem c817 : PaidIndex 25 817 := by
  have sub : c817bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c817bounds.Sublist Caps97u1.bounds)
  exact c817tree.paid (domain := p97.wheel) (blocks := c817bounds) (fun c h => Caps97u1.sound c (sub h)) 25 817 (by decide +kernel)
def c818bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(114,25)]
def c818tree : CapTree := .leaf
theorem c818 : PaidIndex 25 818 := by
  have sub : c818bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c818bounds.Sublist Caps97u1.bounds)
  exact c818tree.paid (domain := p97.wheel) (blocks := c818bounds) (fun c h => Caps97u1.sound c (sub h)) 25 818 (by decide +kernel)
def c819bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24)]
def c819tree : CapTree := .leaf
theorem c819 : PaidIndex 25 819 := by
  have sub : c819bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c819bounds.Sublist Caps97u1.bounds)
  exact c819tree.paid (domain := p97.wheel) (blocks := c819bounds) (fun c h => Caps97u1.sound c (sub h)) 25 819 (by decide +kernel)
def c898bounds : List (ℕ × ℕ) := [(9,4),(10,4)]
def c898tree : CapTree := (.slab (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf)))) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)))
theorem c898 : PaidIndex 25 898 := by
  have sub : c898bounds ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : c898bounds.Sublist Caps97u1.bounds)
  exact c898tree.paid (domain := p97.wheel) (blocks := c898bounds) (fun c h => Caps97u1.sound c (sub h)) 25 898 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 25 j } := [⟨803, c803⟩,⟨804, c804⟩,⟨805, c805⟩,⟨806, c806⟩,⟨807, c807⟩,⟨808, c808⟩,⟨809, c809⟩,⟨810, c810⟩,⟨811, c811⟩,⟨812, c812⟩,⟨813, c813⟩,⟨814, c814⟩,⟨815, c815⟩,⟨816, c816⟩,⟨817, c817⟩,⟨818, c818⟩,⟨819, c819⟩,⟨898, c898⟩]
def batch : PaidBatch 25 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 18 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow25Part07

namespace LegendreP2.Proofs.H25.Wheel25
def batch : PaidBatch 25 := LayerRow25.batch |>.merge WheelTables.WheelRow25Part00.batch |>.merge WheelTables.WheelRow25Part01.batch |>.merge WheelTables.WheelRow25Part02.batch |>.merge WheelTables.WheelRow25Part03.batch |>.merge WheelTables.WheelRow25Part04.batch |>.merge WheelTables.WheelRow25Part05.batch |>.merge WheelTables.WheelRow25Part06.batch |>.merge WheelTables.WheelRow25Part07.batch
def slots : List ℕ := [635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 898, 899, 900, 901, 908, 909, 910, 911, 938]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 25 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 194 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel25
