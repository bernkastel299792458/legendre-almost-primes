import LegendreP2.Proofs.H25.Registry
import Caps73u10
import Caps73u4
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c617bounds : List (ℕ × ℕ) := [(21190,3106),(21580,3169),(22020,3227),(22470,3293),(23040,3361),(23670,3446),(24360,3540),(25110,3642),(25940,3755),(26890,3880),(27520,3967),(27800,4005),(27970,4022),(28130,4043),(28150,4045),(28500,4095),(28840,4146),(29280,4196),(29780,4260),(30310,4334),(30900,4409),(31560,4497),(32310,4591),(33180,4701),(34140,4827),(35230,4968),(36400,5127),(36920,5187)]
def c617tree : CapTree := (.slab .leaf .leaf)
theorem c617 : PaidIndex 24 617 := by
  have sub : c617bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c617bounds.Sublist Caps73u10.bounds)
  exact c617tree.paid (domain := p73.wheel) (blocks := c617bounds) (fun c h => Caps73u10.sound c (sub h)) 24 617 (by decide +kernel)
def c618bounds : List (ℕ × ℕ) := [(20430,3014),(20770,3055),(21190,3106),(21580,3169),(22020,3227),(22470,3293),(23040,3361),(23670,3446),(24360,3540),(25110,3642),(25940,3755),(26690,3845),(26890,3880),(26940,3883),(27200,3920),(27260,3932),(27470,3958),(27760,3997),(28100,4040),(28440,4087),(28810,4138),(29250,4192),(29750,4256),(30280,4329),(30880,4406),(31540,4493),(32300,4589),(33130,4699),(34110,4820),(35210,4964),(35760,5043)]
def c618tree : CapTree := (.slab .leaf .leaf)
theorem c618 : PaidIndex 24 618 := by
  have sub : c618bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c618bounds.Sublist Caps73u10.bounds)
  exact c618tree.paid (domain := p73.wheel) (blocks := c618bounds) (fun c h => Caps73u10.sound c (sub h)) 24 618 (by decide +kernel)
def c619bounds : List (ℕ × ℕ) := [(19840,2931),(20160,2972),(20470,3020),(20830,3066),(21270,3120),(21690,3183),(22170,3249),(22710,3319),(23320,3401),(24000,3492),(24750,3594),(25580,3707),(25780,3733),(25950,3757),(26140,3781),(26420,3810),(26430,3811),(26720,3851),(27010,3895),(27280,3937),(27600,3974),(27970,4022),(28390,4077),(28810,4138),(29300,4199),(29840,4270),(30450,4349),(31160,4438),(31890,4542),(32710,4647),(33710,4767),(34640,4889)]
def c619tree : CapTree := (.slab .leaf .leaf)
theorem c619 : PaidIndex 24 619 := by
  have sub : c619bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c619bounds.Sublist Caps73u10.bounds)
  exact c619tree.paid (domain := p73.wheel) (blocks := c619bounds) (fun c h => Caps73u10.sound c (sub h)) 24 619 (by decide +kernel)
def c620bounds : List (ℕ × ℕ) := [(19220,2845),(19500,2881),(19800,2922),(20100,2968),(20420,3012),(20810,3061),(21260,3118),(21710,3187),(22200,3253),(22790,3328),(23430,3415),(24160,3512),(24930,3622),(25040,3636),(25170,3652),(25280,3670),(25420,3686),(25580,3707),(25620,3712),(25770,3731),(25970,3759),(26190,3788),(26470,3820),(26760,3859),(27090,3903),(27410,3951),(27760,3997),(28170,4049),(28590,4108),(29040,4170),(29550,4236),(30130,4309),(30830,4395),(31560,4497),(32380,4602),(33310,4722),(33550,4752)]
def c620tree : CapTree := (.slab .leaf .leaf)
theorem c620 : PaidIndex 24 620 := by
  have sub : c620bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c620bounds.Sublist Caps73u10.bounds)
  exact c620tree.paid (domain := p73.wheel) (blocks := c620bounds) (fun c h => Caps73u10.sound c (sub h)) 24 620 (by decide +kernel)
def c621bounds : List (ℕ × ℕ) := [(18930,2803),(19160,2838),(19410,2870),(19680,2909),(19960,2949),(20280,2991),(20620,3040),(21010,3090),(21470,3149),(21960,3218),(22460,3292),(23070,3367),(23730,3458),(24480,3557),(24550,3566),(24660,3578),(24760,3597),(24840,3601),(24890,3611),(24970,3629),(25110,3642),(25230,3660),(25350,3679),(25500,3696),(25680,3718),(25890,3743),(26100,3776),(26370,3807),(26700,3846),(27000,3894),(27280,3937),(27620,3978),(28000,4028),(28420,4083),(28830,4143),(29320,4204),(29860,4275),(30480,4355),(31210,4445),(32030,4552),(32490,4615)]
def c621tree : CapTree := (.slab .leaf .leaf)
theorem c621 : PaidIndex 24 621 := by
  have sub : c621bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c621bounds.Sublist Caps73u10.bounds)
  exact c621tree.paid (domain := p73.wheel) (blocks := c621bounds) (fun c h => Caps73u10.sound c (sub h)) 24 621 (by decide +kernel)
def c622bounds : List (ℕ × ℕ) := [(18640,2766),(18830,2799),(19090,2829),(19400,2868),(19720,2914),(20060,2961),(20420,3012),(20830,3066),(21330,3129),(21860,3204),(22410,3284),(23060,3365),(23760,3462),(24220,3519),(24360,3540),(24460,3555),(24520,3560),(24680,3583),(24870,3606),(25030,3634),(25200,3657),(25380,3682),(25590,3709),(25870,3739),(26140,3781),(26470,3820),(26830,3869),(27200,3920),(27600,3974),(28020,4032),(28500,4095),(29010,4164),(29610,4240),(30270,4326),(31030,4424),(31850,4535),(31980,4549)]
def c622tree : CapTree := (.slab .leaf .leaf)
theorem c622 : PaidIndex 24 622 := by
  have sub : c622bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c622bounds.Sublist Caps73u10.bounds)
  exact c622tree.paid (domain := p73.wheel) (blocks := c622bounds) (fun c h => Caps73u10.sound c (sub h)) 24 622 (by decide +kernel)
def c623bounds : List (ℕ × ℕ) := [(18000,2684),(18150,2703),(18340,2728),(18560,2757),(18780,2790),(19040,2822),(19320,2862),(19640,2903),(19990,2951),(20360,3005),(20810,3061),(21320,3128),(21860,3204),(22410,3284),(23070,3367),(23420,3413),(23540,3426),(23630,3443),(23710,3455),(23810,3468),(23900,3483),(24010,3495),(24080,3502),(24160,3512),(24290,3533),(24450,3552),(24630,3575),(24850,3602),(25030,3634),(25230,3660),(25440,3689),(25690,3721),(25950,3757),(26290,3795),(26690,3845),(27090,3903),(27480,3960),(27910,4018),(28400,4081),(28920,4152),(29490,4230),(30170,4312),(30910,4412),(31470,4479)]
def c623tree : CapTree := (.slab .leaf .leaf)
theorem c623 : PaidIndex 24 623 := by
  have sub : c623bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c623bounds.Sublist Caps73u10.bounds)
  exact c623tree.paid (domain := p73.wheel) (blocks := c623bounds) (fun c h => Caps73u10.sound c (sub h)) 24 623 (by decide +kernel)
def c624bounds : List (ℕ × ℕ) := [(17470,2609),(17610,2629),(17770,2650),(17920,2674),(18100,2696),(18300,2723),(18540,2754),(18780,2790),(19060,2827),(19400,2868),(19780,2919),(20180,2976),(20610,3037),(21150,3102),(21690,3183),(22290,3264),(22680,3313),(22720,3322),(22750,3326),(22810,3331),(22850,3340),(22890,3345),(22920,3352),(22970,3355),(22980,3357),(23060,3365),(23130,3377),(23200,3387),(23310,3397),(23340,3403),(23420,3413),(23570,3429),(23700,3452),(23820,3469),(23980,3489),(24160,3512),(24340,3538),(24540,3564),(24750,3594),(24930,3622),(25160,3651),(25410,3685),(25690,3721),(26010,3763),(26370,3807),(26800,3862),(27220,3925),(27660,3986),(28180,4051),(28740,4127),(29340,4208),(30050,4296),(30480,4355)]
def c624tree : CapTree := (.slab .leaf .leaf)
theorem c624 : PaidIndex 24 624 := by
  have sub : c624bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c624bounds.Sublist Caps73u10.bounds)
  exact c624tree.paid (domain := p73.wheel) (blocks := c624bounds) (fun c h => Caps73u10.sound c (sub h)) 24 624 (by decide +kernel)
def c625bounds : List (ℕ × ℕ) := [(16930,2534),(17030,2550),(17130,2563),(17260,2579),(17430,2600),(17590,2625),(17770,2650),(17960,2676),(18150,2703),(18380,2733),(18650,2768),(18960,2809),(19280,2856),(19640,2903),(20040,2956),(20460,3018),(20970,3080),(21520,3158),(22120,3241),(22260,3257),(22590,3306),(22630,3308),(22970,3355),(23420,3413),(23880,3479),(24420,3547),(24960,3627),(25280,3670),(25570,3705),(25590,3709),(25850,3738),(25900,3747),(26290,3795),(26730,3852),(27180,3917),(27650,3984),(28230,4053),(28810,4138),(29450,4222),(29530,4232)]
def c625tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c625 : PaidIndex 24 625 := by
  have sub : c625bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c625bounds.Sublist Caps73u10.bounds)
  exact c625tree.paid (domain := p73.wheel) (blocks := c625bounds) (fun c h => Caps73u10.sound c (sub h)) 24 625 (by decide +kernel)
def c626bounds : List (ℕ × ℕ) := [(16390,2461),(16450,2473),(16560,2484),(16670,2500),(16810,2517),(16950,2538),(17080,2559),(17260,2579),(17460,2606),(17650,2636),(17870,2664),(18110,2698),(18380,2733),(18680,2775),(19020,2820),(19410,2870),(19830,2929),(20290,2993),(20820,3063),(21400,3143),(21560,3165),(21890,3210),(21930,3217),(22260,3257),(22680,3313),(23130,3377),(23660,3444),(24240,3523),(24540,3564),(24860,3604),(24880,3609),(25050,3638),(25170,3652),(25540,3698),(25920,3751),(26370,3807),(26860,3873),(27340,3945),(27900,4015),(28530,4099),(28600,4110)]
def c626tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c626 : PaidIndex 24 626 := by
  have sub : c626bounds ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : c626bounds.Sublist Caps73u10.bounds)
  exact c626tree.paid (domain := p73.wheel) (blocks := c626bounds) (fun c h => Caps73u10.sound c (sub h)) 24 626 (by decide +kernel)
def c627bounds : List (ℕ × ℕ) := [(16300,2395),(16828,2466),(17432,2546),(18112,2637),(18860,2740),(19688,2853),(20616,2978),(21064,3032),(21260,3057),(21540,3100),(22084,3170),(22688,3251),(23384,3339),(24212,3442),(25100,3564),(26060,3695),(27160,3836),(27696,3908)]
def c627tree : CapTree := (.slab .leaf .leaf)
theorem c627 : PaidIndex 24 627 := by
  have sub : c627bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c627bounds.Sublist Caps73u4.bounds)
  exact c627tree.paid (domain := p73.wheel) (blocks := c627bounds) (fun c h => Caps73u4.sound c (sub h)) 24 627 (by decide +kernel)
def c628bounds : List (ℕ × ℕ) := [(15792,2328),(16264,2393),(16820,2465),(17444,2549),(18160,2644),(18932,2752),(19824,2869),(20368,2946),(20612,2977),(20820,3002),(21344,3070),(21916,3147),(22528,3231),(23244,3322),(24064,3428),(24992,3549),(25960,3685),(26824,3798)]
def c628tree : CapTree := (.slab .leaf .leaf)
theorem c628 : PaidIndex 24 628 := by
  have sub : c628bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c628bounds.Sublist Caps73u4.bounds)
  exact c628tree.paid (domain := p73.wheel) (blocks := c628bounds) (fun c h => Caps73u4.sound c (sub h)) 24 628 (by decide +kernel)
def c629bounds : List (ℕ × ℕ) := [(15280,2260),(15720,2316),(16200,2382),(16756,2456),(17384,2541),(18108,2636),(18900,2746),(19712,2857),(19800,2865),(19980,2893),(20104,2908),(20540,2966),(21040,3030),(21564,3103),(22164,3179),(22824,3270),(23604,3367),(24512,3482),(25464,3616),(25980,3687)]
def c629tree : CapTree := (.slab .leaf .leaf)
theorem c629 : PaidIndex 24 629 := by
  have sub : c629bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c629bounds.Sublist Caps73u4.bounds)
  exact c629tree.paid (domain := p73.wheel) (blocks := c629bounds) (fun c h => Caps73u4.sound c (sub h)) 24 629 (by decide +kernel)
def c630bounds : List (ℕ × ℕ) := [(14856,2202),(15300,2262),(15796,2329),(16380,2405),(17016,2494),(17736,2591),(18576,2700),(19192,2781),(19368,2808),(19620,2843),(20100,2907),(20616,2978),(21228,3054),(21908,3145),(22660,3246),(23536,3357),(24532,3487),(25164,3576)]
def c630tree : CapTree := (.slab .leaf .leaf)
theorem c630 : PaidIndex 24 630 := by
  have sub : c630bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c630bounds.Sublist Caps73u4.bounds)
  exact c630tree.paid (domain := p73.wheel) (blocks := c630bounds) (fun c h => Caps73u4.sound c (sub h)) 24 630 (by decide +kernel)
def c631bounds : List (ℕ × ℕ) := [(14408,2138),(14812,2196),(15272,2258),(15792,2328),(16392,2407),(17044,2498),(17796,2598),(18572,2699),(18652,2712),(18776,2725),(18944,2754),(19384,2809),(19872,2875),(20372,2947),(20964,3021),(21636,3108),(22400,3209),(23244,3322),(24240,3447),(24376,3467)]
def c631tree : CapTree := (.slab .leaf .leaf)
theorem c631 : PaidIndex 24 631 := by
  have sub : c631bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c631bounds.Sublist Caps73u4.bounds)
  exact c631tree.paid (domain := p73.wheel) (blocks := c631bounds) (fun c h => Caps73u4.sound c (sub h)) 24 631 (by decide +kernel)
def c632bounds : List (ℕ × ℕ) := [(13972,2078),(14376,2133),(14796,2193),(15272,2258),(15820,2331),(16440,2414),(17140,2509),(17932,2616),(17984,2620),(18200,2651),(18368,2671),(18804,2728),(19272,2793),(19748,2862),(20280,2933),(20888,3012),(21560,3102),(22332,3202),(23212,3317),(23608,3369)]
def c632tree : CapTree := (.slab .leaf .leaf)
theorem c632 : PaidIndex 24 632 := by
  have sub : c632bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c632bounds.Sublist Caps73u4.bounds)
  exact c632tree.paid (domain := p73.wheel) (blocks := c632bounds) (fun c h => Caps73u4.sound c (sub h)) 24 632 (by decide +kernel)
def c633bounds : List (ℕ × ℕ) := [(13560,2021),(13956,2075),(14388,2135),(14856,2202),(15396,2273),(16000,2356),(16672,2448),(17432,2546),(17460,2551),(17644,2575),(17768,2595),(18168,2645),(18624,2705),(19128,2772),(19644,2848),(20220,2924),(20884,3011),(21636,3108),(22476,3221),(22864,3276)]
def c633tree : CapTree := (.slab .leaf .leaf)
theorem c633 : PaidIndex 24 633 := by
  have sub : c633bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c633bounds.Sublist Caps73u4.bounds)
  exact c633tree.paid (domain := p73.wheel) (blocks := c633bounds) (fun c h => Caps73u4.sound c (sub h)) 24 633 (by decide +kernel)
def c634bounds : List (ℕ × ℕ) := [(13128,1962),(13476,2009),(13864,2063),(14308,2122),(14784,2190),(15316,2263),(15896,2344),(16580,2433),(16848,2469),(17104,2506),(17140,2509),(17464,2553),(17820,2601),(18228,2654),(18680,2715),(19200,2782),(19740,2859),(20316,2940),(21004,3026),(21780,3128),(22148,3178)]
def c634tree : CapTree := (.slab .leaf .leaf)
theorem c634 : PaidIndex 24 634 := by
  have sub : c634bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c634bounds.Sublist Caps73u4.bounds)
  exact c634tree.paid (domain := p73.wheel) (blocks := c634bounds) (fun c h => Caps73u4.sound c (sub h)) 24 634 (by decide +kernel)
def c635bounds : List (ℕ × ℕ) := [(12740,1907),(13072,1954),(13440,2005),(13860,2061),(14328,2126),(14840,2198),(15420,2276),(16056,2365),(16320,2399),(16580,2433),(16600,2436),(16900,2478),(17252,2522),(17644,2575),(18100,2634),(18592,2702),(19164,2775),(19740,2859),(20368,2946),(21116,3040),(21452,3085)]
def c635tree : CapTree := (.slab .leaf .leaf)
theorem c635 : PaidIndex 24 635 := by
  have sub : c635bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c635bounds.Sublist Caps73u4.bounds)
  exact c635tree.paid (domain := p73.wheel) (blocks := c635bounds) (fun c h => Caps73u4.sound c (sub h)) 24 635 (by decide +kernel)
def c636bounds : List (ℕ × ℕ) := [(12348,1855),(12672,1900),(13032,1950),(13440,2005),(13900,2068),(14420,2139),(14980,2219),(15628,2305),(15824,2332),(16072,2367),(16092,2369),(16408,2409),(16756,2456),(17136,2508),(17576,2565),(18068,2631),(18624,2705),(19228,2788),(19884,2877),(20612,2977),(20776,2995)]
def c636tree : CapTree := (.slab .leaf .leaf)
theorem c636 : PaidIndex 24 636 := by
  have sub : c636bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c636bounds.Sublist Caps73u4.bounds)
  exact c636tree.paid (domain := p73.wheel) (blocks := c636bounds) (fun c h => Caps73u4.sound c (sub h)) 24 636 (by decide +kernel)
def c637bounds : List (ℕ × ℕ) := [(12200,1832),(12516,1880),(12900,1929),(13324,1988),(13792,2054),(14328,2126),(14896,2209),(15564,2296),(15580,2299),(15588,2301),(15868,2338),(16184,2380),(16528,2427),(16908,2479),(17360,2536),(17840,2604),(18424,2676),(19008,2763),(19668,2851),(20124,2910)]
def c637tree : CapTree := (.slab .leaf .leaf)
theorem c637 : PaidIndex 24 637 := by
  have sub : c637bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c637bounds.Sublist Caps73u4.bounds)
  exact c637tree.paid (domain := p73.wheel) (blocks := c637bounds) (fun c h => Caps73u4.sound c (sub h)) 24 637 (by decide +kernel)
def c638bounds : List (ℕ × ℕ) := [(11980,1804),(12296,1847),(12624,1895),(13012,1946),(13440,2005),(13944,2072),(14476,2150),(15060,2232),(15328,2265),(15340,2268),(15580,2299),(15852,2337),(16176,2378),(16524,2426),(16900,2478),(17348,2535),(17824,2602),(18380,2673),(18960,2756),(19624,2844),(19804,2867)]
def c638tree : CapTree := (.slab .leaf .leaf)
theorem c638 : PaidIndex 24 638 := by
  have sub : c638bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c638bounds.Sublist Caps73u4.bounds)
  exact c638tree.paid (domain := p73.wheel) (blocks := c638bounds) (fun c h => Caps73u4.sound c (sub h)) 24 638 (by decide +kernel)
def c639bounds : List (ℕ × ℕ) := [(11608,1755),(11920,1794),(12268,1842),(12628,1896),(13036,1951),(13508,2015),(14028,2087),(14596,2168),(14852,2201),(15060,2232),(15104,2238),(15320,2264),(15624,2304),(15932,2349),(16304,2396),(16704,2452),(17188,2512),(17700,2584),(18284,2662),(18920,2749),(19492,2830)]
def c639tree : CapTree := (.slab .leaf .leaf)
theorem c639 : PaidIndex 24 639 := by
  have sub : c639bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c639bounds.Sublist Caps73u4.bounds)
  exact c639tree.paid (domain := p73.wheel) (blocks := c639bounds) (fun c h => Caps73u4.sound c (sub h)) 24 639 (by decide +kernel)
def c640bounds : List (ℕ × ℕ) := [(11256,1705),(11524,1742),(11812,1783),(12184,1828),(12564,1886),(12992,1944),(13484,2011),(14028,2087),(14404,2137),(14604,2169),(14640,2171),(14644,2172),(14848,2199),(15092,2236),(15396,2273),(15724,2318),(16084,2368),(16500,2422),(16952,2485),(17464,2553),(18064,2630),(18736,2720),(18876,2743)]
def c640tree : CapTree := (.slab .leaf .leaf)
theorem c640 : PaidIndex 24 640 := by
  have sub : c640bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c640bounds.Sublist Caps73u4.bounds)
  exact c640tree.paid (domain := p73.wheel) (blocks := c640bounds) (fun c h => Caps73u4.sound c (sub h)) 24 640 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨617, c617⟩,⟨618, c618⟩,⟨619, c619⟩,⟨620, c620⟩,⟨621, c621⟩,⟨622, c622⟩,⟨623, c623⟩,⟨624, c624⟩,⟨625, c625⟩,⟨626, c626⟩,⟨627, c627⟩,⟨628, c628⟩,⟨629, c629⟩,⟨630, c630⟩,⟨631, c631⟩,⟨632, c632⟩,⟨633, c633⟩,⟨634, c634⟩,⟨635, c635⟩,⟨636, c636⟩,⟨637, c637⟩,⟨638, c638⟩,⟨639, c639⟩,⟨640, c640⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part00
