import LegendreP2.Proofs.H25.Registry
import Caps67u10
import Caps67u4
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c598bounds : List (ℕ × ℕ) := [(20480,3021),(20840,3068),(21280,3121),(21710,3187),(22190,3252),(22730,3324),(23340,3403),(24010,3495),(24760,3597),(25590,3709),(26570,3833),(27110,3910),(27330,3944),(27600,3976),(27620,3980),(27680,3992),(27860,4015),(28180,4054),(28530,4100),(28910,4151),(29320,4206),(29800,4267),(30300,4335),(30870,4407),(31500,4490),(32160,4582),(32900,4680),(33740,4788),(34680,4910),(35610,5046),(36640,5182),(36900,5213)]
def c598tree : CapTree := (.slab .leaf .leaf)
theorem c598 : PaidIndex 23 598 := by
  have sub : c598bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c598bounds.Sublist Caps67u10.bounds)
  exact c598tree.paid (domain := p67.wheel) (blocks := c598bounds) (fun c h => Caps67u10.sound c (sub h)) 23 598 (by decide +kernel)
def c600bounds : List (ℕ × ℕ) := [(19300,2861),(19600,2898),(19920,2942),(20280,2991),(20670,3045),(21170,3103),(21660,3177),(22190,3252),(22810,3331),(23530,3424),(24290,3533),(25130,3646),(25500,3696),(25680,3718),(25890,3743),(26070,3771),(26100,3776),(26360,3807),(26670,3844),(26970,3890),(27260,3934),(27600,3976),(27970,4025),(28390,4080),(28820,4141),(29310,4203),(29840,4274),(30430,4351),(31130,4438),(31850,4541),(32610,4645),(33450,4755),(34420,4879),(34740,4916)]
def c600tree : CapTree := (.slab .leaf .leaf)
theorem c600 : PaidIndex 23 600 := by
  have sub : c600bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c600bounds.Sublist Caps67u10.bounds)
  exact c600tree.paid (domain := p67.wheel) (blocks := c600bounds) (fun c h => Caps67u10.sound c (sub h)) 23 600 (by decide +kernel)
def c601bounds : List (ℕ × ℕ) := [(18760,2786),(19040,2822),(19350,2864),(19690,2911),(20060,2961),(20460,3018),(20960,3078),(21500,3154),(22060,3235),(22710,3319),(23440,3417),(24260,3527),(24760,3597),(24910,3618),(25090,3641),(25140,3649),(25260,3666),(25340,3679),(25460,3692),(25690,3721),(25940,3755),(26200,3790),(26530,3828),(26880,3878),(27230,3929),(27620,3980),(28020,4035),(28480,4095),(28960,4162),(29520,4233),(30160,4315),(30870,4407),(31640,4512),(32500,4624),(33410,4749),(33710,4782)]
def c601tree : CapTree := (.slab .leaf .leaf)
theorem c601 : PaidIndex 23 601 := by
  have sub : c601bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c601bounds.Sublist Caps67u10.bounds)
  exact c601tree.paid (domain := p67.wheel) (blocks := c601bounds) (fun c h => Caps67u10.sound c (sub h)) 23 601 (by decide +kernel)
def c602bounds : List (ℕ × ℕ) := [(18200,2710),(18430,2739),(18680,2775),(18980,2813),(19290,2858),(19640,2903),(20040,2956),(20440,3016),(20960,3078),(21510,3155),(22080,3236),(22730,3324),(23510,3422),(24010,3495),(24160,3512),(24290,3533),(24360,3540),(24450,3552),(24610,3572),(24630,3575),(24850,3602),(25030,3634),(25230,3660),(25440,3689),(25690,3721),(25950,3757),(26280,3794),(26670,3844),(27060,3900),(27450,3958),(27860,4015),(28350,4074),(28840,4147),(29390,4218),(30040,4299),(30780,4394),(31550,4501),(32400,4615),(32700,4656)]
def c602tree : CapTree := (.slab .leaf .leaf)
theorem c602 : PaidIndex 23 602 := by
  have sub : c602bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c602bounds.Sublist Caps67u10.bounds)
  exact c602tree.paid (domain := p67.wheel) (blocks := c602bounds) (fun c h => Caps67u10.sound c (sub h)) 23 602 (by decide +kernel)
def c603bounds : List (ℕ × ℕ) := [(17650,2636),(17830,2661),(18030,2688),(18240,2717),(18510,2748),(18780,2790),(19120,2831),(19510,2883),(19910,2940),(20340,3002),(20830,3066),(21390,3140),(21990,3223),(22680,3313),(23310,3397),(23420,3413),(23490,3419),(23570,3429),(23700,3452),(23820,3469),(23900,3483),(23980,3489),(24160,3512),(24340,3538),(24540,3564),(24750,3594),(24930,3622),(25160,3651),(25410,3685),(25690,3721),(26010,3763),(26370,3809),(26760,3861),(27180,3919),(27620,3980),(28110,4045),(28640,4116),(29250,4194),(29910,4284),(30660,4381),(31500,4490),(31730,4526)]
def c603tree : CapTree := (.slab .leaf .leaf)
theorem c603 : PaidIndex 23 603 := by
  have sub : c603bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c603bounds.Sublist Caps67u10.bounds)
  exact c603tree.paid (domain := p67.wheel) (blocks := c603bounds) (fun c h => Caps67u10.sound c (sub h)) 23 603 (by decide +kernel)
def c604bounds : List (ℕ × ℕ) := [(17130,2563),(17300,2584),(17500,2610),(17710,2640),(17910,2672),(18140,2702),(18410,2737),(18700,2778),(19020,2820),(19410,2870),(19830,2929),(20280,2991),(20800,3059),(21370,3138),(21990,3223),(22700,3318),(22910,3350),(23210,3389),(23350,3406),(23830,3472),(24390,3541),(24960,3627),(25620,3712),(26320,3801),(26370,3809),(26730,3854),(26740,3857),(27180,3919),(27640,3984),(28160,4050),(28740,4128),(29350,4212),(30060,4302),(30790,4396)]
def c604tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c604 : PaidIndex 23 604 := by
  have sub : c604bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c604bounds.Sublist Caps67u10.bounds)
  exact c604tree.paid (domain := p67.wheel) (blocks := c604bounds) (fun c h => Caps67u10.sound c (sub h)) 23 604 (by decide +kernel)
def c605bounds : List (ℕ × ℕ) := [(16920,2532),(17070,2556),(17260,2579),(17470,2609),(17710,2640),(17960,2676),(18220,2715),(18540,2754),(18920,2802),(19290,2858),(19740,2916),(20240,2984),(20800,3059),(21400,3143),(22060,3235),(22260,3257),(22330,3268),(22380,3277),(22410,3284),(22450,3290),(22490,3296),(22520,3302),(22540,3304),(22590,3306),(22690,3317),(22810,3331),(22900,3348),(23050,3363),(23180,3384),(23340,3403),(23540,3426),(23720,3457),(23900,3483),(24130,3509),(24390,3541),(24660,3578),(24920,3620),(25200,3657),(25550,3700),(25920,3751),(26350,3806),(26820,3869),(27270,3935),(27780,4004),(28380,4079),(29010,4165),(29770,4260),(29870,4282)]
def c605tree : CapTree := (.slab .leaf .leaf)
theorem c605 : PaidIndex 23 605 := by
  have sub : c605bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c605bounds.Sublist Caps67u10.bounds)
  exact c605tree.paid (domain := p67.wheel) (blocks := c605bounds) (fun c h => Caps67u10.sound c (sub h)) 23 605 (by decide +kernel)
def c606bounds : List (ℕ × ℕ) := [(16620,2496),(16750,2512),(16920,2532),(17070,2556),(17260,2579),(17470,2609),(17710,2640),(17960,2676),(18220,2715),(18540,2754),(18920,2802),(19290,2858),(19740,2916),(20240,2984),(20800,3059),(21400,3143),(21900,3212),(21910,3215),(21940,3217),(21980,3221),(22020,3227),(22050,3231),(22060,3235),(22080,3236),(22120,3241),(22160,3246),(22200,3253),(22210,3255),(22260,3257),(22330,3268),(22380,3277),(22410,3284),(22450,3290),(22490,3296),(22520,3302),(22590,3306),(22690,3317),(22810,3331),(22900,3348),(23050,3363),(23180,3384),(23340,3403),(23540,3426),(23720,3457),(23900,3483),(24130,3509),(24390,3541),(24660,3578),(24920,3620),(25200,3657),(25550,3700),(25920,3751),(26350,3806),(26820,3869),(27270,3935),(27780,4004),(28380,4079),(29010,4165),(29420,4222)]
def c606tree : CapTree := (.slab .leaf .leaf)
theorem c606 : PaidIndex 23 606 := by
  have sub : c606bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c606bounds.Sublist Caps67u10.bounds)
  exact c606tree.paid (domain := p67.wheel) (blocks := c606bounds) (fun c h => Caps67u10.sound c (sub h)) 23 606 (by decide +kernel)
def c607bounds : List (ℕ × ℕ) := [(16170,2425),(16280,2445),(16390,2461),(16470,2477),(16590,2489),(16720,2508),(16870,2527),(17030,2550),(17200,2575),(17430,2600),(17650,2636),(17890,2668),(18150,2703),(18480,2743),(18790,2793),(19170,2840),(19610,2899),(20070,2963),(20600,3035),(21220,3114),(21560,3165),(21880,3208),(21890,3210),(21900,3212),(22290,3264),(22720,3322),(23190,3386),(23710,3455),(24290,3533),(24720,3589),(24920,3620),(24990,3631),(25180,3655),(25280,3670),(25620,3712),(26010,3763),(26460,3819),(26940,3885),(27450,3958),(28000,4031),(28620,4113),(28980,4164)]
def c607tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c607 : PaidIndex 23 607 := by
  have sub : c607bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c607bounds.Sublist Caps67u10.bounds)
  exact c607tree.paid (domain := p67.wheel) (blocks := c607bounds) (fun c h => Caps67u10.sound c (sub h)) 23 607 (by decide +kernel)
def c608bounds : List (ℕ × ℕ) := [(15730,2366),(15840,2382),(16010,2401),(16170,2425),(16330,2450),(16460,2476),(16610,2494),(16810,2517),(17000,2548),(17230,2577),(17510,2611),(17790,2654),(18100,2696),(18480,2743),(18920,2802),(19400,2868),(19910,2940),(20460,3018),(20980,3083),(21150,3102),(21250,3116),(21360,3135),(21720,3189),(22150,3245),(22650,3308),(23180,3384),(23760,3462),(24000,3492),(24330,3535),(24440,3550),(24450,3552),(24680,3583),(25030,3634),(25420,3686),(25890,3743),(26430,3813),(26980,3893),(27570,3972),(28120,4046)]
def c608tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c608 : PaidIndex 23 608 := by
  have sub : c608bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c608bounds.Sublist Caps67u10.bounds)
  exact c608tree.paid (domain := p67.wheel) (blocks := c608bounds) (fun c h => Caps67u10.sound c (sub h)) 23 608 (by decide +kernel)
def c609bounds : List (ℕ × ℕ) := [(15624,2304),(16140,2373),(16696,2451),(17360,2536),(18108,2636),(18924,2750),(19856,2874),(20424,2956),(20636,2984),(20868,3013),(21384,3079),(21932,3155),(22528,3236),(23208,3324),(23960,3424),(24780,3535),(25648,3656),(26604,3784),(27280,3872)]
def c609tree : CapTree := (.slab .leaf .leaf)
theorem c609 : PaidIndex 23 609 := by
  have sub : c609bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c609bounds.Sublist Caps67u4.bounds)
  exact c609tree.paid (domain := p67.wheel) (blocks := c609bounds) (fun c h => Caps67u4.sound c (sub h)) 23 609 (by decide +kernel)
def c610bounds : List (ℕ × ℕ) := [(15192,2246),(15712,2315),(16268,2394),(16908,2479),(17652,2577),(18516,2690),(19456,2822),(19892,2880),(20040,2897),(20356,2945),(20884,3014),(21468,3092),(22108,3178),(22804,3273),(23596,3376),(24500,3493),(25440,3626),(26468,3764)]
def c610tree : CapTree := (.slab .leaf .leaf)
theorem c610 : PaidIndex 23 610 := by
  have sub : c610bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c610bounds.Sublist Caps67u4.bounds)
  exact c610tree.paid (domain := p67.wheel) (blocks := c610bounds) (fun c h => Caps67u4.sound c (sub h)) 23 610 (by decide +kernel)
def c611bounds : List (ℕ × ℕ) := [(14736,2185),(15192,2246),(15720,2316),(16308,2397),(16968,2487),(17716,2588),(18592,2702),(19296,2799),(19460,2823),(19728,2859),(20204,2923),(20744,2993),(21340,3073),(21984,3161),(22692,3257),(23496,3362),(24376,3481),(25300,3611),(25680,3660)]
def c611tree : CapTree := (.slab .leaf .leaf)
theorem c611 : PaidIndex 23 611 := by
  have sub : c611bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c611bounds.Sublist Caps67u4.bounds)
  exact c611tree.paid (domain := p67.wheel) (blocks := c611bounds) (fun c h => Caps67u4.sound c (sub h)) 23 611 (by decide +kernel)
def c612bounds : List (ℕ × ℕ) := [(14328,2126),(14748,2187),(15216,2251),(15760,2323),(16388,2406),(17080,2502),(17868,2607),(18748,2721),(18804,2728),(18896,2746),(19184,2779),(19624,2845),(20108,2910),(20628,2982),(21240,3059),(21908,3150),(22608,3249),(23420,3353),(24320,3473),(24916,3553)]
def c612tree : CapTree := (.slab .leaf .leaf)
theorem c612 : PaidIndex 23 612 := by
  have sub : c612bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c612bounds.Sublist Caps67u4.bounds)
  exact c612tree.paid (domain := p67.wheel) (blocks := c612bounds) (fun c h => Caps67u4.sound c (sub h)) 23 612 (by decide +kernel)
def c613bounds : List (ℕ × ℕ) := [(13908,2069),(14328,2126),(14784,2190),(15280,2260),(15848,2336),(16504,2423),(17260,2523),(18132,2639),(18172,2646),(18348,2670),(18572,2699),(18972,2758),(19440,2818),(19932,2887),(20472,2960),(21092,3041),(21780,3133),(22524,3235),(23352,3345),(24172,3454)]
def c613tree : CapTree := (.slab .leaf .leaf)
theorem c613 : PaidIndex 23 613 := by
  have sub : c613bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c613bounds.Sublist Caps67u4.bounds)
  exact c613tree.paid (domain := p67.wheel) (blocks := c613bounds) (fun c h => Caps67u4.sound c (sub h)) 23 613 (by decide +kernel)
def c614bounds : List (ℕ × ℕ) := [(13516,2016),(13924,2071),(14376,2133),(14860,2203),(15420,2276),(16048,2363),(16776,2460),(17620,2571),(17648,2576),(17820,2601),(18032,2628),(18484,2685),(18932,2752),(19448,2819),(20032,2896),(20632,2983),(21336,3072),(22100,3177),(22920,3290),(23452,3358)]
def c614tree : CapTree := (.slab .leaf .leaf)
theorem c614 : PaidIndex 23 614 := by
  have sub : c614bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c614bounds.Sublist Caps67u4.bounds)
  exact c614tree.paid (domain := p67.wheel) (blocks := c614bounds) (fun c h => Caps67u4.sound c (sub h)) 23 614 (by decide +kernel)
def c615bounds : List (ℕ × ℕ) := [(13132,1963),(13516,2016),(13956,2075),(14432,2142),(14940,2216),(15556,2294),(16228,2388),(16984,2491),(17124,2506),(17304,2529),(17492,2554),(17900,2609),(18364,2670),(18856,2737),(19404,2811),(20020,2894),(20664,2986),(21396,3082),(22216,3191),(22756,3267)]
def c615tree : CapTree := (.slab .leaf .leaf)
theorem c615 : PaidIndex 23 615 := by
  have sub : c615bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c615bounds.Sublist Caps67u4.bounds)
  exact c615tree.paid (domain := p67.wheel) (blocks := c615bounds) (fun c h => Caps67u4.sound c (sub h)) 23 615 (by decide +kernel)
def c616bounds : List (ℕ × ℕ) := [(12744,1909),(13092,1958),(13484,2011),(13944,2072),(14432,2142),(14944,2217),(15564,2296),(16252,2391),(16596,2435),(16804,2463),(16892,2477),(17244,2521),(17640,2573),(18096,2633),(18588,2701),(19128,2773),(19696,2855),(20312,2940),(21032,3032),(21832,3139),(22080,3174)]
def c616tree : CapTree := (.slab .leaf .leaf)
theorem c616 : PaidIndex 23 616 := by
  have sub : c616bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c616bounds.Sublist Caps67u4.bounds)
  exact c616tree.paid (domain := p67.wheel) (blocks := c616bounds) (fun c h => Caps67u4.sound c (sub h)) 23 616 (by decide +kernel)
def c617bounds : List (ℕ × ℕ) := [(12392,1861),(12748,1910),(13144,1964),(13584,2023),(14076,2092),(14604,2169),(15208,2250),(15896,2344),(16132,2372),(16316,2399),(16440,2414),(16784,2461),(17192,2513),(17640,2573),(18140,2641),(18688,2716),(19284,2798),(19932,2887),(20652,2984),(21420,3086)]
def c617tree : CapTree := (.slab .leaf .leaf)
theorem c617 : PaidIndex 23 617 := by
  have sub : c617bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c617bounds.Sublist Caps67u4.bounds)
  exact c617tree.paid (domain := p67.wheel) (blocks := c617bounds) (fun c h => Caps67u4.sound c (sub h)) 23 617 (by decide +kernel)
def c618bounds : List (ℕ × ℕ) := [(12052,1812),(12392,1861),(12764,1913),(13176,1971),(13656,2034),(14196,2108),(14788,2192),(15460,2283),(15672,2308),(15844,2335),(15944,2351),(16252,2391),(16608,2438),(16984,2491),(17436,2547),(17928,2615),(18512,2689),(19168,2777),(19868,2875),(20616,2980),(20784,2998)]
def c618tree : CapTree := (.slab .leaf .leaf)
theorem c618 : PaidIndex 23 618 := by
  have sub : c618bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c618bounds.Sublist Caps67u4.bounds)
  exact c618tree.paid (domain := p67.wheel) (blocks := c618bounds) (fun c h => Caps67u4.sound c (sub h)) 23 618 (by decide +kernel)
def c619bounds : List (ℕ × ℕ) := [(11700,1766),(12048,1810),(12420,1865),(12828,1922),(13312,1986),(13844,2060),(14440,2143),(15068,2235),(15192,2246),(15388,2273),(15464,2284),(15780,2325),(16140,2373),(16528,2427),(16952,2485),(17444,2549),(18000,2622),(18632,2707),(19332,2802),(20092,2907),(20164,2918)]
def c619tree : CapTree := (.slab .leaf .leaf)
theorem c619 : PaidIndex 23 619 := by
  have sub : c619bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c619bounds.Sublist Caps67u4.bounds)
  exact c619tree.paid (domain := p67.wheel) (blocks := c619bounds) (fun c h => Caps67u4.sound c (sub h)) 23 619 (by decide +kernel)
def c620bounds : List (ℕ × ℕ) := [(11360,1719),(11648,1761),(11996,1805),(12364,1859),(12804,1916),(13308,1985),(13864,2063),(14472,2149),(14732,2184),(14940,2216),(14948,2218),(15216,2251),(15532,2291),(15876,2339),(16252,2391),(16668,2447),(17148,2510),(17688,2582),(18296,2663),(18956,2755),(19564,2837)]
def c620tree : CapTree := (.slab .leaf .leaf)
theorem c620 : PaidIndex 23 620 := by
  have sub : c620bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c620bounds.Sublist Caps67u4.bounds)
  exact c620tree.paid (domain := p67.wheel) (blocks := c620bounds) (fun c h => Caps67u4.sound c (sub h)) 23 620 (by decide +kernel)
def c621bounds : List (ℕ × ℕ) := [(11172,1694),(11440,1732),(11732,1773),(12084,1818),(12480,1873),(12936,1934),(13440,2005),(14004,2083),(14496,2153),(14508,2154),(14724,2183),(14944,2217),(15208,2250),(15524,2290),(15868,2338),(16240,2389),(16652,2445),(17128,2507),(17668,2579),(18276,2660),(18932,2752),(18984,2759)]
def c621tree : CapTree := (.slab .leaf .leaf)
theorem c621 : PaidIndex 23 621 := by
  have sub : c621bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c621bounds.Sublist Caps67u4.bounds)
  exact c621tree.paid (domain := p67.wheel) (blocks := c621bounds) (fun c h => Caps67u4.sound c (sub h)) 23 621 (by decide +kernel)
def c622bounds : List (ℕ × ℕ) := [(11056,1675),(11360,1719),(11700,1766),(12088,1819),(12508,1879),(13004,1945),(13580,2022),(14220,2111),(14300,2120),(14340,2128),(14584,2166),(14860,2203),(15168,2244),(15532,2291),(15920,2346),(16360,2404),(16860,2470),(17432,2546),(18096,2633),(18696,2717)]
def c622tree : CapTree := (.slab .leaf .leaf)
theorem c622 : PaidIndex 23 622 := by
  have sub : c622bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c622bounds.Sublist Caps67u4.bounds)
  exact c622tree.paid (domain := p67.wheel) (blocks := c622bounds) (fun c h => Caps67u4.sound c (sub h)) 23 622 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨598, c598⟩,⟨600, c600⟩,⟨601, c601⟩,⟨602, c602⟩,⟨603, c603⟩,⟨604, c604⟩,⟨605, c605⟩,⟨606, c606⟩,⟨607, c607⟩,⟨608, c608⟩,⟨609, c609⟩,⟨610, c610⟩,⟨611, c611⟩,⟨612, c612⟩,⟨613, c613⟩,⟨614, c614⟩,⟨615, c615⟩,⟨616, c616⟩,⟨617, c617⟩,⟨618, c618⟩,⟨619, c619⟩,⟨620, c620⟩,⟨621, c621⟩,⟨622, c622⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part00
