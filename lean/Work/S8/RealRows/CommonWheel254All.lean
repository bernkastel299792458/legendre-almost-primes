import RowWheel
import S8.RealRows.ActualS8Row254
import Caps67u4
import Caps73u4
import CapsGroup113
import CapsGroup127
import S8.RealRows.Remainder
import CapsGroup109
import CapsGroup97
import Caps73u1
import Caps67u1
namespace ClosedCusp.HighWheel.CommonWheel254At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ116K0 : List (ℕ×ℕ) := [(21460,3086),(21696,3116),(21924,3148),(22180,3182),(22208,3184),(22420,3212),(22472,3220),(22592,3240),(22760,3262),(22984,3291),(23068,3301),(23100,3304),(23232,3319),(23444,3347),(23536,3357),(23696,3377),(23848,3400),(23964,3412),(24120,3433),(24288,3452),(24304,3457),(24528,3486),(24632,3499),(24772,3519),(24988,3548),(24996,3550),(25068,3560),(25232,3584),(25484,3618),(25772,3656),(25980,3685)]
theorem paidJ116K0 : PrimeHeightJob row job116 (job116.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K0
def capsJ116K1 : List (ℕ×ℕ) := [(20812,3001),(20992,3023),(21184,3048),(21376,3074),(21560,3102),(21696,3116),(21804,3131),(21864,3139),(22020,3163),(22056,3166),(22084,3170),(22208,3184),(22420,3212),(22524,3230),(22604,3243),(22716,3255),(22824,3270),(22860,3274),(22972,3289),(23016,3294),(23168,3313),(23232,3319),(23280,3329),(23392,3340),(23520,3355),(23536,3357),(23696,3377),(23820,3395),(23848,3400),(23964,3412),(24120,3433),(24304,3457),(24528,3486),(24752,3517)]
theorem paidJ116K1 : PrimeHeightJob row job116 (job116.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K1
def capsJ116K2 : List (ℕ×ℕ) := [(20172,2917),(20244,2927),(20300,2936),(20372,2947),(20448,2957),(20548,2968),(20656,2983),(20764,2993),(20916,3013),(21072,3035),(21260,3057),(21460,3086),(21676,3114),(21740,3122),(21804,3131),(21864,3139),(21908,3145),(21924,3148),(21992,3158),(22064,3168),(22128,3175),(22164,3179),(22208,3184),(22292,3196),(22404,3210),(22512,3227),(22592,3240),(22712,3254),(22824,3270),(22900,3279),(23016,3294),(23168,3313),(23280,3329),(23492,3351),(23696,3377),(23964,3412),(24048,3425)]
theorem paidJ116K2 : PrimeHeightJob row job116 (job116.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K2
def capsJ116K3 : List (ℕ×ℕ) := [(19192,2781),(19356,2806),(19472,2826),(19624,2844),(19812,2867),(19880,2876),(20016,2893),(20152,2914),(20220,2924),(20272,2932),(20376,2948),(20448,2957),(20548,2968),(20596,2975),(20656,2983),(20764,2993),(20796,2996),(20888,3012),(20932,3017),(21000,3024),(21052,3031),(21228,3054),(21260,3057),(21384,3075),(21480,3089),(21560,3102),(21664,3113),(21728,3121),(21740,3122),(21872,3141),(21968,3154),(22000,3160),(22164,3179),(22180,3182),(22332,3202),(22456,3218),(22512,3227),(22612,3245),(22768,3263),(22972,3289),(23168,3313),(23384,3339)]
theorem paidJ116K3 : PrimeHeightJob row job116 (job116.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K3
def capsJ116K4 : List (ℕ×ℕ) := [(18828,2733),(18984,2759),(19200,2782),(19416,2814),(19468,2825),(19596,2841),(19628,2845),(19740,2859),(19780,2864),(19900,2881),(20076,2901),(20200,2921),(20268,2931),(20300,2936),(20400,2951),(20480,2959),(20540,2966),(20700,2986),(20856,3008),(20944,3019),(21064,3032),(21196,3050),(21292,3062),(21328,3067),(21480,3089),(21660,3111),(21816,3133),(21992,3158),(22128,3175)]
theorem paidJ116K4 : PrimeHeightJob row job116 (job116.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K4
def capsJ117K0 : List (ℕ×ℕ) := [(18168,2645),(18284,2662),(18444,2680),(18624,2705),(18804,2728),(18920,2749),(18984,2759),(19052,2766),(19224,2786),(19356,2806),(19404,2811),(19476,2827),(19564,2837),(19656,2850),(19740,2859),(19748,2862),(19884,2877),(20016,2893),(20092,2906),(20160,2915),(20188,2920),(20228,2926),(20292,2935),(20316,2940),(20376,2948),(20416,2953),(20472,2958),(20568,2971),(20580,2972),(20680,2985),(20796,2996),(20884,3011),(20920,3014),(21064,3032),(21260,3057),(21452,3085),(21636,3108)]
theorem paidJ117K0 : PrimeHeightJob row job117 (job117.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K0
def capsJ117K1 : List (ℕ×ℕ) := [(17644,2575),(17736,2591),(17840,2604),(18000,2622),(18168,2645),(18284,2662),(18424,2676),(18444,2680),(18544,2695),(18640,2709),(18652,2712),(18736,2720),(18804,2728),(18932,2752),(18984,2759),(19052,2766),(19164,2775),(19228,2788),(19272,2793),(19384,2809),(19404,2811),(19428,2817),(19504,2831),(19624,2844),(19656,2850),(19700,2855),(19740,2859),(19812,2867),(19884,2877),(19940,2888),(20016,2893),(20100,2907),(20152,2914),(20160,2915),(20228,2926),(20292,2935),(20372,2947),(20472,2958),(20580,2972),(20680,2985),(20820,3002),(20916,3013)]
theorem paidJ117K1 : PrimeHeightJob row job117 (job117.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K1
def capsJ117K2 : List (ℕ×ℕ) := [(17148,2510),(17276,2525),(17412,2544),(17560,2563),(17700,2584),(17772,2596),(17864,2606),(17972,2619),(18064,2630),(18112,2637),(18192,2650),(18240,2655),(18424,2676),(18452,2682),(18544,2695),(18604,2703),(18640,2709),(18760,2724),(18808,2729),(18864,2741),(18884,2744),(18960,2756),(19120,2771),(19128,2772),(19192,2781),(19272,2793),(19328,2801),(19404,2811),(19424,2816),(19452,2820),(19524,2832),(19540,2835),(19584,2840),(19596,2841),(19688,2853),(19800,2865),(19896,2880),(20016,2893),(20152,2914),(20272,2932),(20352,2943)]
theorem paidJ117K2 : PrimeHeightJob row job117 (job117.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K2
def capsJ117K3 : List (ℕ×ℕ) := [(16240,2389),(16356,2403),(16472,2419),(16608,2438),(16768,2458),(16840,2468),(16920,2481),(16940,2483),(16984,2491),(17080,2502),(17232,2518),(17280,2526),(17376,2540),(17444,2549),(17508,2557),(17532,2562),(17640,2573),(17700,2584),(17720,2589),(17820,2601),(17900,2609),(17940,2617),(18096,2633),(18132,2639),(18172,2646),(18228,2654),(18268,2658),(18364,2670),(18372,2672),(18416,2675),(18496,2686),(18592,2702),(18724,2719),(18816,2730),(18856,2737),(18972,2758),(18984,2759),(19128,2773),(19284,2798),(19452,2820),(19624,2845),(19824,2870)]
theorem paidJ117K3 : PrimeHeightJob row job117 (job117.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K3 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K3.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K3
def capsJ117K4 : List (ℕ×ℕ) := [(15688,2311),(15788,2327),(15876,2339),(15972,2353),(16092,2369),(16224,2387),(16308,2397),(16392,2407),(16396,2408),(16500,2422),(16576,2432),(16596,2435),(16704,2452),(16756,2456),(16828,2466),(16892,2477),(16952,2485),(17012,2493),(17080,2502),(17196,2514),(17264,2524),(17316,2531),(17368,2538),(17436,2547),(17444,2549),(17500,2556),(17576,2565),(17648,2576),(17712,2587),(17776,2597),(17864,2606),(17972,2619),(18024,2625),(18104,2635),(18228,2654),(18368,2671),(18528,2692),(18688,2716)]
theorem paidJ117K4 : PrimeHeightJob row job117 (job117.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K4 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K4.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K4
def capsJ118K0 : List (ℕ×ℕ) := [(15336,2267),(15444,2279),(15560,2295),(15680,2310),(15800,2330),(15896,2344),(15924,2347),(15972,2353),(16052,2364),(16060,2366),(16156,2376),(16172,2377),(16252,2391),(16388,2406),(16500,2422),(16524,2426),(16576,2432),(16648,2444),(16660,2446),(16732,2454),(16764,2457),(16820,2465),(16912,2480),(16984,2491),(17080,2502),(17140,2509),(17232,2518),(17304,2529),(17384,2541),(17460,2551),(17576,2565),(17688,2582),(17776,2597),(17908,2611),(18024,2625)]
theorem paidJ118K0 : PrimeHeightJob row job118 (job118.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K0
def capsJ118K1 : List (ℕ×ℕ) := [(14940,2216),(15020,2227),(15116,2239),(15236,2253),(15364,2271),(15520,2289),(15532,2291),(15624,2304),(15720,2316),(15736,2319),(15844,2335),(15848,2336),(15972,2353),(16052,2364),(16132,2372),(16144,2374),(16228,2388),(16300,2395),(16328,2400),(16432,2413),(16440,2414),(16576,2432),(16620,2440),(16676,2449),(16696,2451),(16764,2457),(16860,2470),(16940,2483),(16984,2491),(17072,2500),(17080,2502),(17212,2516),(17360,2536),(17516,2558),(17668,2579)]
theorem paidJ118K1 : PrimeHeightJob row job118 (job118.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K1
end ClosedCusp.HighWheel.CommonWheel254At0

namespace ClosedCusp.HighWheel.CommonWheel254At0
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(116,0),(116,1),(116,2),(116,3),(116,4),(117,0),(117,1),(117,2),(117,3),(117,4),(118,0),(118,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job116=b := Option.some.inj jb
    subst b
    change job116.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ116K0
  rcases hp with rfl | hp
  · have e : job116=b := Option.some.inj jb
    subst b
    change job116.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ116K1
  rcases hp with rfl | hp
  · have e : job116=b := Option.some.inj jb
    subst b
    change job116.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ116K2
  rcases hp with rfl | hp
  · have e : job116=b := Option.some.inj jb
    subst b
    change job116.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ116K3
  rcases hp with rfl | hp
  · have e : job116=b := Option.some.inj jb
    subst b
    change job116.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ116K4
  rcases hp with rfl | hp
  · have e : job117=b := Option.some.inj jb
    subst b
    change job117.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ117K0
  rcases hp with rfl | hp
  · have e : job117=b := Option.some.inj jb
    subst b
    change job117.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ117K1
  rcases hp with rfl | hp
  · have e : job117=b := Option.some.inj jb
    subst b
    change job117.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ117K2
  rcases hp with rfl | hp
  · have e : job117=b := Option.some.inj jb
    subst b
    change job117.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ117K3
  rcases hp with rfl | hp
  · have e : job117=b := Option.some.inj jb
    subst b
    change job117.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ117K4
  rcases hp with rfl | hp
  · have e : job118=b := Option.some.inj jb
    subst b
    change job118.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ118K0
  subst pair
  have e : job118=b := Option.some.inj jb
  subst b
  change job118.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ118K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At0

namespace ClosedCusp.HighWheel.CommonWheel254At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ118K2 : List (ℕ×ℕ) := [(14540,2159),(14628,2171),(14732,2184),(14848,2199),(14944,2217),(15040,2229),(15060,2232),(15092,2236),(15168,2244),(15204,2248),(15264,2256),(15380,2271),(15420,2276),(15516,2288),(15608,2303),(15672,2308),(15696,2313),(15780,2325),(15800,2330),(15868,2338),(15932,2349),(15988,2355),(16036,2360),(16156,2376),(16176,2378),(16228,2388),(16260,2392),(16328,2400),(16396,2408),(16472,2419),(16552,2430),(16560,2431),(16596,2435),(16632,2442),(16752,2455),(16872,2473),(16980,2490),(17104,2506),(17192,2513)]
theorem paidJ118K2 : PrimeHeightJob row job118 (job118.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K2
def capsJ118K3 : List (ℕ×ℕ) := [(13780,2052),(13896,2067),(14020,2085),(14172,2104),(14288,2119),(14324,2125),(14376,2133),(14472,2149),(14568,2163),(14604,2169),(14684,2177),(14772,2188),(14784,2190),(14796,2193),(14860,2203),(14916,2211),(14948,2218),(14992,2221),(15040,2229),(15060,2232),(15152,2242),(15204,2248),(15264,2256),(15280,2260),(15328,2265),(15384,2272),(15396,2273),(15460,2283),(15520,2289),(15552,2293),(15628,2305),(15688,2311),(15724,2318),(15820,2331),(15848,2336),(15920,2346),(16000,2356),(16044,2361),(16172,2377),(16176,2378),(16308,2397),(16448,2417),(16596,2435),(16708,2453)]
theorem paidJ118K3 : PrimeHeightJob row job118 (job118.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K3
def capsJ118K4 : List (ℕ×ℕ) := [(13092,1958),(13152,1966),(13232,1978),(13340,1991),(13452,2007),(13580,2022),(13584,2023),(13668,2036),(13716,2045),(13748,2049),(13860,2061),(13872,2064),(13972,2078),(14032,2088),(14080,2094),(14100,2096),(14184,2106),(14196,2108),(14220,2111),(14260,2118),(14360,2130),(14368,2132),(14448,2145),(14508,2154),(14536,2158),(14564,2162),(14580,2165),(14604,2169),(14640,2171),(14656,2173),(14676,2175),(14700,2179),(14704,2181),(14736,2185),(14748,2187),(14796,2193),(14852,2201),(14896,2209),(14940,2216),(14948,2218),(15000,2223),(15060,2232),(15120,2240),(15204,2248),(15264,2256),(15300,2262),(15420,2276),(15556,2294),(15696,2313),(15800,2330)]
theorem paidJ118K4 : PrimeHeightJob row job118 (job118.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K4 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K4.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K4
def capsJ119K0 : List (ℕ×ℕ) := [(13032,1950),(13128,1962),(13216,1977),(13324,1988),(13440,2005),(13492,2013),(13584,2023),(13676,2037),(13760,2051),(13872,2064),(13972,2078),(13980,2079),(14028,2087),(14100,2096),(14184,2106),(14260,2118),(14360,2130),(14448,2145),(14476,2150),(14508,2154),(14536,2158),(14564,2162),(14596,2168),(14644,2172),(14700,2179),(14772,2188),(14840,2198),(14896,2209),(14944,2217),(15000,2223),(15020,2227)]
theorem paidJ119K0 : PrimeHeightJob row job119 (job119.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K0
def capsJ119K1 : List (ℕ×ℕ) := [(12676,1901),(12760,1912),(12852,1924),(12944,1936),(13064,1953),(13128,1962),(13152,1966),(13184,1973),(13248,1981),(13292,1983),(13340,1991),(13424,2004),(13440,2005),(13552,2020),(13592,2026),(13640,2031),(13676,2037),(13684,2038),(13748,2049),(13808,2055),(13824,2058),(13920,2070),(14016,2084),(14068,2091),(14112,2098),(14180,2105),(14228,2113),(14308,2122),(14360,2130),(14376,2133),(14420,2139),(14440,2143),(14476,2150),(14536,2158),(14596,2168),(14676,2175),(14772,2188),(14860,2203),(14940,2216)]
theorem paidJ119K1 : PrimeHeightJob row job119 (job119.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K1
def capsJ119K2 : List (ℕ×ℕ) := [(12324,1850),(12368,1860),(12448,1868),(12516,1880),(12604,1890),(12684,1902),(12740,1907),(12772,1914),(12804,1916),(12860,1926),(12900,1929),(12936,1934),(13008,1946),(13024,1948),(13064,1953),(13080,1955),(13148,1965),(13180,1972),(13200,1975),(13216,1977),(13240,1980),(13292,1983),(13324,1988),(13344,1991),(13380,1998),(13400,2001),(13440,2005),(13500,2014),(13540,2018),(13584,2023),(13664,2035),(13684,2038),(13692,2041),(13712,2044),(13736,2046),(13744,2048),(13768,2051),(13808,2055),(13824,2058),(13844,2060),(13876,2065),(13924,2071),(13972,2078),(14020,2085),(14076,2092),(14128,2101),(14204,2109),(14288,2119),(14376,2133),(14460,2146),(14520,2156),(14552,2161)]
theorem paidJ119K2 : PrimeHeightJob row job119 (job119.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K2
def capsJ119K3 : List (ℕ×ℕ) := [(11688,1764),(11760,1777),(11828,1787),(11928,1796),(12052,1812),(12084,1818),(12152,1827),(12196,1831),(12252,1839),(12340,1854),(12452,1869),(12488,1875),(12528,1883),(12560,1885),(12604,1890),(12644,1897),(12740,1907),(12780,1915),(12824,1921),(12924,1933),(12944,1936),(12956,1940),(13020,1947),(13028,1949),(13080,1955),(13116,1961),(13160,1967),(13172,1969),(13232,1978),(13324,1988),(13332,1990),(13404,2002),(13484,2011),(13584,2023),(13652,2033),(13684,2038),(13816,2056),(13948,2073),(14052,2090),(14128,2101)]
theorem paidJ119K3 : PrimeHeightJob row job119 (job119.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K3 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K3.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K3
def capsJ119K4 : List (ℕ×ℕ) := [(11060,1676),(11120,1688),(11196,1697),(11232,1702),(11260,1706),(11296,1711),(11340,1716),(11372,1721),(11424,1728),(11440,1732),(11464,1736),(11528,1743),(11536,1744),(11596,1753),(11608,1755),(11648,1761),(11684,1763),(11708,1768),(11728,1772),(11760,1777),(11812,1783),(11820,1784),(11888,1790),(11900,1791),(11928,1796),(11940,1799),(11944,1801),(12000,1806),(12020,1808),(12048,1810),(12064,1814),(12088,1819),(12104,1821),(12192,1830),(12208,1833),(12248,1838),(12256,1840),(12268,1842),(12292,1845),(12300,1848),(12336,1853),(12340,1854),(12348,1855),(12364,1859),(12420,1865),(12452,1869),(12488,1875),(12500,1877),(12504,1878),(12516,1880),(12560,1885),(12600,1889),(12608,1891),(12620,1894),(12660,1897),(12672,1900),(12696,1904),(12700,1905),(12708,1906),(12764,1913),(12780,1915),(12816,1919),(12828,1922),(12868,1927),(12912,1932),(12948,1937),(12992,1944),(13036,1951),(13080,1955),(13148,1965),(13172,1969),(13292,1983),(13380,1998)]
theorem paidJ119K4 : PrimeHeightJob row job119 (job119.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K4 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K4.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K4
def capsJ119K5 : List (ℕ×ℕ) := [(10932,1660),(11000,1669),(11072,1679),(11112,1686),(11136,1690),(11160,1693),(11184,1695),(11208,1700),(11264,1707),(11300,1712),(11340,1716),(11356,1718),(11376,1722),(11416,1727),(11464,1736),(11504,1739),(11528,1743),(11556,1746),(11580,1750),(11604,1754),(11648,1761),(11700,1766),(11708,1768),(11728,1772),(11744,1776),(11760,1777),(11764,1779),(11792,1782),(11820,1784),(11888,1790),(11920,1794),(11940,1799),(11952,1802),(11992,1805),(12000,1806),(12064,1814),(12108,1822),(12120,1824),(12152,1827),(12200,1832),(12208,1833),(12268,1842),(12324,1850),(12348,1855),(12360,1858),(12392,1861),(12420,1865),(12456,1870),(12488,1875),(12516,1880),(12560,1885),(12608,1891),(12644,1897)]
theorem paidJ119K5 : PrimeHeightJob row job119 (job119.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K5 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K5.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K5
def capsJ120K0 : List (ℕ×ℕ) := [(10748,1633),(10820,1642),(10892,1654),(10972,1665),(11068,1678),(11104,1685),(11136,1690),(11140,1692),(11188,1696),(11240,1703),(11264,1707),(11300,1712),(11372,1721),(11432,1731),(11476,1737),(11512,1741),(11556,1746),(11584,1752),(11620,1757),(11684,1763),(11728,1772),(11764,1779),(11820,1784),(11912,1793),(11940,1799),(11980,1804),(12000,1806),(12048,1810),(12080,1817),(12104,1821),(12188,1829),(12268,1842),(12340,1854),(12420,1865),(12500,1877),(12508,1879)]
theorem paidJ120K0 : PrimeHeightJob row job120 (job120.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K0
def capsJ120K1 : List (ℕ×ℕ) := [(10472,1594),(10576,1606),(10680,1621),(10776,1638),(10828,1644),(10884,1652),(10892,1654),(10964,1663),(11000,1669),(11052,1674),(11068,1678),(11116,1687),(11172,1694),(11196,1697),(11208,1700),(11240,1703),(11288,1710),(11340,1716),(11380,1723),(11400,1725),(11456,1734),(11528,1743),(11576,1749),(11604,1754),(11640,1759),(11688,1764),(11724,1771),(11760,1777),(11792,1782),(11844,1787),(11888,1790),(11924,1795),(12000,1806),(12088,1819),(12200,1832),(12288,1844)]
theorem paidJ120K1 : PrimeHeightJob row job120 (job120.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K1
def capsJ120K2 : List (ℕ×ℕ) := [(9940,1516),(9964,1523),(10000,1530),(10052,1535),(10080,1540),(10084,1542),(10108,1546),(10152,1551),(10176,1554),(10228,1560),(10236,1562),(10276,1566),(10296,1568),(10328,1572),(10352,1575),(10356,1576),(10380,1581),(10424,1586),(10432,1588),(10460,1593),(10480,1596),(10532,1601),(10548,1602),(10568,1604),(10576,1606),(10616,1612),(10628,1614),(10664,1618),(10672,1619),(10700,1625),(10740,1632),(10764,1635),(10772,1637),(10776,1638),(10828,1644),(10836,1645),(10840,1647),(10848,1649),(10852,1650),(10860,1651),(10884,1652),(10912,1658),(10932,1660),(10960,1662),(10964,1663),(10980,1666),(11000,1669),(11032,1671),(11044,1673),(11052,1674),(11060,1676),(11084,1681),(11100,1684),(11104,1685),(11120,1688),(11136,1690),(11160,1693),(11196,1697),(11204,1699),(11228,1701),(11232,1702),(11244,1704),(11260,1706),(11296,1711),(11304,1713),(11340,1716),(11380,1723),(11392,1724),(11424,1728),(11440,1732),(11452,1733),(11464,1736),(11508,1740),(11512,1741),(11524,1742),(11528,1743),(11556,1746),(11580,1750),(11596,1753),(11608,1755),(11640,1759),(11648,1761),(11688,1764),(11708,1768),(11720,1770),(11760,1777),(11764,1779),(11768,1780),(11844,1787),(11940,1799),(11980,1804)]
theorem paidJ120K2 : PrimeHeightJob row job120 (job120.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K2 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K2.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K2
end ClosedCusp.HighWheel.CommonWheel254At12

namespace ClosedCusp.HighWheel.CommonWheel254At12
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(118,2),(118,3),(118,4),(119,0),(119,1),(119,2),(119,3),(119,4),(119,5),(120,0),(120,1),(120,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job118=b := Option.some.inj jb
    subst b
    change job118.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ118K2
  rcases hp with rfl | hp
  · have e : job118=b := Option.some.inj jb
    subst b
    change job118.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ118K3
  rcases hp with rfl | hp
  · have e : job118=b := Option.some.inj jb
    subst b
    change job118.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ118K4
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K0
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K1
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K2
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K3
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K4
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K5
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K0
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K1
  subst pair
  have e : job120=b := Option.some.inj jb
  subst b
  change job120.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ120K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At12

namespace ClosedCusp.HighWheel.CommonWheel254At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ120K3 : List (ℕ×ℕ) := [(9336,1438),(9368,1442),(9412,1447),(9452,1453),(9508,1460),(9568,1468),(9644,1478),(9700,1483),(9744,1490),(9756,1492),(9812,1501),(9848,1505),(9888,1509),(9960,1521),(9988,1529),(10000,1530),(10016,1533),(10052,1535),(10068,1539),(10080,1540),(10104,1545),(10132,1549),(10152,1551),(10168,1553),(10176,1554),(10188,1556),(10220,1559),(10232,1561),(10276,1566),(10352,1575),(10356,1576),(10380,1581),(10420,1585),(10428,1587),(10448,1591),(10460,1593),(10476,1595),(10508,1598),(10568,1604),(10612,1611),(10628,1614),(10680,1621),(10712,1626),(10720,1629),(10772,1637),(10820,1642),(10836,1645),(10896,1655),(10928,1659),(10964,1663),(11052,1674),(11116,1687),(11196,1697),(11288,1710),(11300,1712)]
theorem paidJ120K3 : PrimeHeightJob row job120 (job120.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K3
def capsJ120K4 : List (ℕ×ℕ) := [(9128,1408),(9196,1416),(9256,1425),(9288,1430),(9320,1434),(9336,1438),(9408,1446),(9436,1451),(9484,1457),(9552,1466),(9560,1467),(9632,1475),(9660,1479),(9716,1486),(9728,1487),(9768,1494),(9792,1498),(9808,1500),(9816,1502),(9888,1509),(9900,1511),(9952,1519),(9960,1521),(9972,1525),(9984,1528),(9988,1529),(10012,1532),(10056,1536),(10080,1540),(10100,1544),(10120,1548),(10152,1551),(10176,1554),(10228,1560),(10284,1567),(10328,1572),(10348,1574),(10356,1576),(10408,1583),(10428,1587),(10460,1593),(10516,1599),(10532,1601),(10572,1605),(10624,1613),(10684,1623)]
theorem paidJ120K4 : PrimeHeightJob row job120 (job120.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K4 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K4.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K4
def capsJ121K0 : List (ℕ×ℕ) := [(9092,1404),(9132,1409),(9192,1416),(9256,1425),(9324,1435),(9404,1445),(9412,1447),(9452,1453),(9504,1459),(9560,1467),(9636,1476),(9728,1487),(9736,1489),(9756,1492),(9812,1501),(9888,1509),(9960,1521),(10012,1532),(10064,1538),(10068,1539),(10084,1542),(10104,1545),(10120,1548),(10144,1550),(10176,1554),(10216,1558),(10272,1565),(10348,1574),(10420,1585)]
theorem paidJ121K0 : PrimeHeightJob row job121 (job121.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K0
def capsJ121K1 : List (ℕ×ℕ) := [(8864,1369),(8916,1377),(8964,1384),(8984,1389),(9000,1392),(9032,1395),(9060,1397),(9072,1400),(9120,1406),(9124,1407),(9144,1411),(9160,1413),(9168,1415),(9204,1417),(9212,1418),(9216,1419),(9224,1420),(9256,1425),(9288,1430),(9292,1432),(9320,1434),(9336,1438),(9340,1439),(9352,1440),(9368,1442),(9380,1444),(9384,1444),(9408,1446),(9440,1452),(9452,1453),(9484,1457),(9496,1459),(9508,1460),(9520,1461),(9544,1465),(9552,1466),(9560,1467),(9604,1473),(9608,1474),(9636,1476),(9684,1480),(9692,1482),(9700,1483),(9744,1490),(9756,1492),(9796,1499),(9820,1503),(9868,1507),(9932,1515),(9944,1517),(9960,1521),(9972,1525),(9984,1528),(9988,1529),(10000,1530),(10012,1532),(10020,1534),(10040,1535),(10052,1535),(10080,1540),(10092,1543),(10100,1544),(10112,1547),(10132,1549),(10152,1551),(10176,1554),(10216,1558),(10220,1559),(10276,1566),(10348,1574),(10420,1585)]
theorem paidJ121K1 : PrimeHeightJob row job121 (job121.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K1
def capsJ121K2 : List (ℕ×ℕ) := [(8400,1302),(8476,1312),(8536,1322),(8544,1324),(8608,1329),(8628,1334),(8692,1342),(8724,1347),(8752,1352),(8764,1355),(8820,1360),(8824,1362),(8852,1366),(8868,1370),(8896,1372),(8916,1377),(8944,1380),(8960,1383),(8964,1384),(8980,1388),(8992,1391),(9000,1392),(9004,1394),(9032,1395),(9060,1397),(9064,1399),(9076,1401),(9092,1404),(9112,1406),(9124,1407),(9128,1408),(9156,1412),(9160,1413),(9196,1416),(9212,1418),(9240,1421),(9248,1424),(9256,1425),(9264,1427),(9280,1429),(9300,1432),(9320,1434),(9332,1437),(9352,1440),(9364,1441),(9384,1444),(9404,1445),(9408,1446),(9420,1448),(9436,1451),(9452,1453),(9480,1456),(9484,1457),(9508,1460),(9528,1463),(9548,1465),(9552,1466),(9588,1470),(9600,1472),(9640,1477),(9684,1480),(9704,1484),(9736,1489),(9768,1494),(9848,1505),(9868,1507),(9932,1515),(9944,1517),(10012,1532),(10084,1542),(10104,1545)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ121K4 : List (ℕ×ℕ) := [(7720,1206),(7780,1213),(7844,1222),(7860,1224),(7920,1232),(7984,1242),(7988,1243),(7992,1244),(8024,1249),(8040,1251),(8072,1256),(8100,1261),(8116,1263),(8124,1265),(8152,1269),(8172,1270),(8188,1273),(8224,1279),(8232,1280),(8248,1283),(8260,1285),(8268,1286),(8272,1287),(8300,1289),(8304,1290),(8332,1294),(8344,1297),(8380,1299),(8384,1300),(8400,1302),(8404,1304),(8412,1306),(8444,1308),(8464,1311),(8488,1314),(8512,1318),(8532,1321),(8536,1322),(8572,1326),(8592,1327),(8600,1328),(8616,1331),(8664,1337),(8672,1339),(8704,1344),(8712,1345),(8724,1347),(8732,1349),(8744,1350),(8760,1353),(8800,1358),(8820,1360),(8832,1364),(8864,1369),(8868,1370),(8904,1374),(8944,1380),(8964,1384),(8984,1389),(9000,1392),(9032,1395),(9036,1396)]
theorem paidJ121K4 : PrimeHeightJob row job121 (job121.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K4 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K4.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K4
def capsJ121K5 : List (ℕ×ℕ) := [(7652,1194),(7704,1202),(7764,1210),(7776,1211),(7832,1219),(7840,1221),(7880,1227),(7896,1229),(7948,1237),(7960,1239),(8012,1246),(8020,1247),(8052,1254),(8076,1257),(8080,1259),(8104,1262),(8120,1264),(8132,1266),(8140,1267),(8148,1269),(8176,1271),(8204,1276),(8220,1278),(8232,1280),(8240,1282),(8260,1285),(8268,1286),(8272,1287),(8300,1289),(8304,1290),(8328,1293),(8332,1294),(8344,1297),(8372,1298),(8380,1299),(8404,1304),(8408,1305),(8416,1307),(8444,1308),(8448,1309),(8488,1314),(8492,1315),(8496,1316),(8520,1319),(8528,1320),(8536,1322),(8560,1325),(8572,1326),(8600,1328),(8620,1332),(8628,1334),(8640,1335),(8668,1338),(8684,1340),(8704,1344),(8712,1345),(8744,1350),(8792,1356)]
theorem paidJ121K5 : PrimeHeightJob row job121 (job121.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K5 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K5.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K5
def capsJ122K1 : List (ℕ×ℕ) := [(7108,1120),(7148,1126),(7192,1132),(7208,1136),(7236,1139),(7264,1143),(7284,1146),(7300,1148),(7324,1153),(7332,1154),(7336,1155),(7348,1157),(7360,1159),(7392,1161),(7404,1163),(7416,1165),(7480,1170),(7488,1171),(7516,1177),(7532,1180),(7576,1182),(7580,1183),(7600,1186),(7608,1188),(7644,1193),(7660,1196),(7668,1197),(7692,1200),(7704,1202),(7728,1207),(7776,1211),(7780,1213),(7836,1220),(7844,1222),(7856,1223),(7864,1225),(7896,1229),(7920,1232),(7940,1235),(7956,1238),(7972,1241),(7992,1244),(8020,1247),(8048,1253),(8064,1255),(8072,1256),(8076,1257),(8104,1262),(8124,1265),(8132,1266),(8140,1267),(8152,1269),(8192,1274),(8204,1276),(8208,1277),(8232,1280),(8256,1284),(8268,1286),(8324,1292),(8384,1300),(8400,1302),(8404,1304),(8448,1309),(8528,1320),(8556,1325)]
theorem paidJ122K1 : PrimeHeightJob row job122 (job122.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K1
def capsJ122K2 : List (ℕ×ℕ) := [(6744,1065),(6792,1073),(6856,1081),(6904,1089),(6916,1091),(6948,1096),(6960,1097),(6984,1101),(7008,1105),(7024,1107),(7056,1111),(7072,1113),(7104,1119),(7112,1121),(7124,1123),(7132,1124),(7152,1127),(7156,1128),(7168,1129),(7188,1131),(7192,1132),(7200,1133),(7208,1136),(7232,1138),(7256,1141),(7260,1142),(7264,1143),(7284,1146),(7300,1148),(7308,1149),(7312,1150),(7320,1151),(7332,1154),(7336,1155),(7340,1156),(7348,1157),(7352,1158),(7360,1159),(7364,1160),(7392,1161),(7404,1163),(7416,1165),(7428,1166),(7456,1167),(7468,1169),(7500,1173),(7516,1177),(7528,1179),(7532,1180),(7568,1181),(7576,1182),(7580,1183),(7596,1185),(7620,1189),(7656,1195),(7660,1196),(7676,1199),(7692,1200),(7704,1202),(7728,1207),(7760,1209),(7776,1211),(7828,1218),(7856,1223),(7896,1229),(7940,1235),(7948,1237),(7968,1240),(8040,1251),(8080,1259)]
theorem paidJ122K2 : PrimeHeightJob row job122 (job122.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K2
def capsJ123K2 : List (ℕ×ℕ) := [(5732,908),(5790,917),(5808,921),(5882,930),(5964,941),(6049,954),(6092,960),(6152,968),(6188,973),(6256,981),(6336,994),(6372,1000),(6432,1007),(6480,1017),(6534,1025),(6622,1038),(6723,1052),(6792,1063),(6852,1073)]
theorem paidJ123K2 : PrimeHeightJob row job123 (job123.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K2
def capsJ123K3 : List (ℕ×ℕ) := [(5546,880),(5574,884),(5612,888),(5634,892),(5678,898),(5720,905),(5756,912),(5790,917),(5820,923),(5868,927),(5900,933),(5958,940),(6006,948),(6054,955),(6114,964),(6192,974),(6282,987),(6354,997),(6462,1013)]
theorem paidJ123K3 : PrimeHeightJob row job123 (job123.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K3 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K3.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K3
def capsJ123K4 : List (ℕ×ℕ) := [(5426,866),(5496,875),(5598,886),(5710,903),(5768,916),(5802,920),(5820,923),(5886,931),(5888,932),(5966,942),(6054,955),(6172,969),(6286,988)]
theorem paidJ123K4 : PrimeHeightJob row job123 (job123.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K4
end ClosedCusp.HighWheel.CommonWheel254At24

namespace ClosedCusp.HighWheel.CommonWheel254At24
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(120,3),(120,4),(121,0),(121,1),(121,2),(121,4),(121,5),(122,1),(122,2),(123,2),(123,3),(123,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K3
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K4
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K0
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K1
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K2
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K4
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K5
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K1
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K2
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K2
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K3
  subst pair
  have e : job123=b := Option.some.inj jb
  subst b
  change job123.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ123K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At24

namespace ClosedCusp.HighWheel.CommonWheel254At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ123K5 : List (ℕ×ℕ) := [(5344,854),(5396,862),(5462,870),(5546,880),(5646,894),(5698,902),(5732,908),(5756,912),(5808,921),(5880,929),(5964,941),(6049,954),(6114,964)]
theorem paidJ123K5 : PrimeHeightJob row job123 (job123.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K5 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K5.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K5
def capsJ124K0 : List (ℕ×ℕ) := [(5130,823),(5186,831),(5258,840),(5310,850),(5370,860),(5454,870),(5466,871),(5532,877),(5558,882),(5616,889),(5664,896),(5686,900),(5762,913),(5856,925),(5944,937),(6040,953)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
def capsJ124K1 : List (ℕ×ℕ) := [(4842,781),(4892,787),(4946,795),(4996,804),(5056,812),(5126,822),(5142,826),(5180,829),(5192,833),(5222,835),(5266,842),(5268,843),(5300,849),(5348,855),(5396,862),(5420,864),(5462,870),(5556,881),(5664,896),(5762,913),(5790,917)]
theorem paidJ124K1 : PrimeHeightJob row job124 (job124.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K1 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K1
def capsJ124K2 : List (ℕ×ℕ) := [(4714,760),(4740,766),(4772,770),(4802,776),(4838,780),(4890,786),(4944,794),(4996,804),(5010,806),(5026,808),(5042,811),(5066,813),(5090,817),(5112,819),(5124,821),(5126,822),(5138,825),(5180,829),(5222,835),(5266,842),(5299,849),(5348,855),(5396,862),(5462,870)]
theorem paidJ124K2 : PrimeHeightJob row job124 (job124.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K2
def capsJ124K3 : List (ℕ×ℕ) := [(4618,743),(4652,753),(4712,759),(4754,769),(4800,775),(4860,783),(4878,785),(4899,789),(4928,793),(4958,798),(4980,802),(4996,804),(5010,806),(5042,811),(5073,816),(5124,821),(5180,829),(5234,837),(5292,847),(5312,851)]
theorem paidJ124K3 : PrimeHeightJob row job124 (job124.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K3
def capsJ124K4 : List (ℕ×ℕ) := [(4346,705),(4382,711),(4427,717),(4458,725),(4500,730),(4551,737),(4620,743),(4643,750),(4656,754),(4686,756),(4714,760),(4740,766),(4772,770),(4800,775),(4802,776),(4838,780),(4860,783),(4890,786),(4944,794),(4984,803),(5040,810),(5112,819),(5180,829)]
theorem paidJ124K4 : PrimeHeightJob row job124 (job124.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K4
def capsJ124K5 : List (ℕ×ℕ) := [(4104,670),(4142,675),(4176,681),(4224,686),(4261,694),(4326,700),(4366,708),(4382,711),(4386,712),(4412,715),(4436,720),(4451,724),(4470,726),(4494,728),(4512,733),(4548,736),(4570,739),(4588,742),(4606,742),(4643,750),(4690,757),(4734,765),(4776,771),(4822,779),(4890,786)]
theorem paidJ124K5 : PrimeHeightJob row job124 (job124.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K5
def capsJ124K6 : List (ℕ×ℕ) := [(3972,649),(3976,651),(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4622,744)]
theorem paidJ124K6 : PrimeHeightJob row job124 (job124.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K6 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K6.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K6
def capsJ124K7 : List (ℕ×ℕ) := [(3894,635),(3920,640),(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4326,700),(4382,711),(4436,720),(4492,728)]
theorem paidJ124K7 : PrimeHeightJob row job124 (job124.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K7 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K7.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K7
def capsJ124K8 : List (ℕ×ℕ) := [(3744,614),(3786,620),(3840,628),(3908,637),(3966,647),(3972,649),(3995,652),(4026,658),(4032,659),(4052,663),(4074,667),(4086,669),(4106,671),(4156,676),(4208,685),(4254,692),(4326,700),(4374,709)]
theorem paidJ124K8 : PrimeHeightJob row job124 (job124.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K8 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K8.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K8
def capsJ125K0 : List (ℕ×ℕ) := [(3680,606),(3714,611),(3750,615),(3792,622),(3842,629),(3912,638),(3920,640),(3932,642),(3962,646),(3995,652),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4190,682)]
theorem paidJ125K0 : PrimeHeightJob row job125 (job125.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K0
def capsJ125K1 : List (ℕ×ℕ) := [(3504,577),(3532,584),(3558,588),(3586,593),(3632,598),(3680,606),(3700,608),(3716,612),(3744,614),(3750,615),(3788,621),(3804,624),(3834,627),(3890,634),(3946,644),(3995,652),(4040,661),(4086,669),(4133,675)]
theorem paidJ125K1 : PrimeHeightJob row job125 (job125.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K1 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K1.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K1
end ClosedCusp.HighWheel.CommonWheel254At36

namespace ClosedCusp.HighWheel.CommonWheel254At36
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(123,5),(124,0),(124,1),(124,2),(124,3),(124,4),(124,5),(124,6),(124,7),(124,8),(125,0),(125,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K5
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K0
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K1
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K2
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K3
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K4
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K5
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[6]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K6
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[7]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K7
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[8]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K8
  rcases hp with rfl | hp
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K0
  subst pair
  have e : job125=b := Option.some.inj jb
  subst b
  change job125.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ125K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At36

namespace ClosedCusp.HighWheel.CommonWheel254At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ125K2 : List (ℕ×ℕ) := [(3390,563),(3416,567),(3446,572),(3504,577),(3546,586),(3586,593),(3618,595),(3648,600),(3656,601),(3684,607),(3716,612),(3766,617),(3812,625),(3882,633),(3912,638)]
theorem paidJ125K2 : PrimeHeightJob row job125 (job125.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K2
def capsJ125K3 : List (ℕ×ℕ) := [(3290,548),(3324,551),(3347,556),(3372,561),(3400,565),(3438,570),(3500,576),(3510,578),(3526,583),(3546,586),(3558,588),(3576,591),(3612,594),(3648,600),(3680,606),(3716,612),(3780,618),(3804,624)]
theorem paidJ125K3 : PrimeHeightJob row job125 (job125.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K3 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K3.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K3
def capsJ125K4 : List (ℕ×ℕ) := [(3131,520),(3156,527),(3180,531),(3210,535),(3240,540),(3278,545),(3312,549),(3332,552),(3334,553),(3347,556),(3354,559),(3360,560),(3372,561),(3390,563),(3410,566),(3416,567),(3428,569),(3444,571),(3462,575),(3484,576),(3510,578),(3546,586),(3578,592),(3630,597),(3680,606),(3700,608)]
theorem paidJ125K4 : PrimeHeightJob row job125 (job125.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K4
def capsJ125K5 : List (ℕ×ℕ) := [(3126,519),(3152,526),(3170,530),(3186,533),(3212,536),(3240,540),(3278,545),(3288,547),(3289,548),(3312,549),(3334,553),(3347,556),(3354,559),(3360,560),(3372,561),(3390,563),(3410,566),(3428,569),(3444,571),(3462,575),(3494,576)]
theorem paidJ125K5 : PrimeHeightJob row job125 (job125.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K5
def capsJ126K0 : List (ℕ×ℕ) := [(2948,492),(2960,494),(2982,496),(2994,500),(3002,502),(3010,503),(3024,505),(3048,507),(3072,511),(3102,515),(3131,520),(3150,524),(3158,528),(3170,530),(3182,532),(3204,534),(3216,537),(3236,539),(3264,543),(3288,547),(3324,551),(3347,556),(3372,561),(3410,566),(3444,571),(3484,576)]
theorem paidJ126K0 : PrimeHeightJob row job126 (job126.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K0
def capsJ126K1 : List (ℕ×ℕ) := [(2882,483),(2928,488),(2982,496),(3024,505),(3056,509),(3084,512),(3086,513),(3116,518),(3150,524),(3162,529),(3180,531),(3204,534),(3222,538),(3246,541),(3278,545),(3312,549)]
theorem paidJ126K1 : PrimeHeightJob row job126 (job126.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K1 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K1.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K1
def capsJ126K2 : List (ℕ×ℕ) := [(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3212,536)]
theorem paidJ126K2 : PrimeHeightJob row job126 (job126.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K2
def capsJ126K3 : List (ℕ×ℕ) := [(2646,449),(2680,453),(2716,459),(2762,465),(2816,473),(2840,478),(2880,482),(2934,489),(2946,491),(2986,498),(3048,507),(3116,518),(3126,519)]
theorem paidJ126K3 : PrimeHeightJob row job126 (job126.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K3
def capsJ126K4 : List (ℕ×ℕ) := [(2594,439),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(2960,494)]
theorem paidJ126K4 : PrimeHeightJob row job126 (job126.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K4
def capsJ127K0 : List (ℕ×ℕ) := [(2496,425),(2506,427),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2906,485)]
theorem paidJ127K0 : PrimeHeightJob row job127 (job127.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K0
def capsJ127K1 : List (ℕ×ℕ) := [(2450,413),(2480,419),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2798,470)]
theorem paidJ127K1 : PrimeHeightJob row job127 (job127.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K1
def capsJ127K2 : List (ℕ×ℕ) := [(2370,402),(2386,405),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2716,459)]
theorem paidJ127K2 : PrimeHeightJob row job127 (job127.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K2
end ClosedCusp.HighWheel.CommonWheel254At48

namespace ClosedCusp.HighWheel.CommonWheel254At48
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(125,2),(125,3),(125,4),(125,5),(126,0),(126,1),(126,2),(126,3),(126,4),(127,0),(127,1),(127,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K2
  rcases hp with rfl | hp
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K3
  rcases hp with rfl | hp
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K4
  rcases hp with rfl | hp
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K5
  rcases hp with rfl | hp
  · have e : job126=b := Option.some.inj jb
    subst b
    change job126.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ126K0
  rcases hp with rfl | hp
  · have e : job126=b := Option.some.inj jb
    subst b
    change job126.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ126K1
  rcases hp with rfl | hp
  · have e : job126=b := Option.some.inj jb
    subst b
    change job126.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ126K2
  rcases hp with rfl | hp
  · have e : job126=b := Option.some.inj jb
    subst b
    change job126.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ126K3
  rcases hp with rfl | hp
  · have e : job126=b := Option.some.inj jb
    subst b
    change job126.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ126K4
  rcases hp with rfl | hp
  · have e : job127=b := Option.some.inj jb
    subst b
    change job127.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ127K0
  rcases hp with rfl | hp
  · have e : job127=b := Option.some.inj jb
    subst b
    change job127.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ127K1
  subst pair
  have e : job127=b := Option.some.inj jb
  subst b
  change job127.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ127K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At48

namespace ClosedCusp.HighWheel.CommonWheel254At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ127K3 : List (ℕ×ℕ) := [(2246,383),(2274,387),(2310,391),(2342,398),(2376,403),(2430,409),(2476,418),(2502,426),(2536,431),(2586,437),(2630,445),(2644,448)]
theorem paidJ127K3 : PrimeHeightJob row job127 (job127.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K3
def capsJ127K4 : List (ℕ×ℕ) := [(2178,374),(2198,378),(2226,381),(2260,386),(2312,392),(2318,393),(2352,399),(2360,400),(2386,405),(2440,411),(2483,420),(2502,426)]
theorem paidJ127K4 : PrimeHeightJob row job127 (job127.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K4
def capsJ128K0 : List (ℕ×ℕ) := [(2116,364),(2126,366),(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2421,409)]
theorem paidJ128K0 : PrimeHeightJob row job128 (job128.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K0
def capsJ128K1 : List (ℕ×ℕ) := [(2060,357),(2072,359),(2086,361),(2102,363),(2126,366),(2154,370),(2186,375),(2198,378),(2220,380),(2226,381),(2238,382),(2252,384),(2288,389),(2326,395),(2370,402)]
theorem paidJ128K1 : PrimeHeightJob row job128 (job128.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K1
def capsJ128K2 : List (ℕ×ℕ) := [(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2034,354),(2050,356),(2060,357),(2064,358),(2072,359),(2086,361),(2102,363),(2116,364),(2126,366),(2148,369),(2154,370),(2172,373),(2186,375),(2194,377),(2198,378),(2220,380),(2226,381),(2238,382),(2252,384),(2288,389),(2306,391)]
theorem paidJ128K2 : PrimeHeightJob row job128 (job128.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K2
def capsJ130K3 : List (ℕ×ℕ) := [(1304,228),(1322,231),(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257),(1500,262),(1512,264)]
theorem paidJ130K3 : PrimeHeightJob row job130 (job130.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K3
def capsJ130K4 : List (ℕ×ℕ) := [(1278,224),(1302,227),(1332,232),(1362,237),(1386,242),(1412,247),(1430,249)]
theorem paidJ130K4 : PrimeHeightJob row job130 (job130.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K4
def capsJ131K0 : List (ℕ×ℕ) := [(1266,222),(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1398,244)]
theorem paidJ131K0 : PrimeHeightJob row job131 (job131.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K0
def capsJ131K1 : List (ℕ×ℕ) := [(1232,217),(1254,220),(1268,223),(1286,226),(1314,229),(1344,234),(1370,240),(1398,244)]
theorem paidJ131K1 : PrimeHeightJob row job131 (job131.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K1
def capsJ131K2 : List (ℕ×ℕ) := [(1164,205),(1186,208),(1200,211),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237)]
theorem paidJ131K2 : PrimeHeightJob row job131 (job131.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K2
def capsJ131K3 : List (ℕ×ℕ) := [(1098,194),(1110,196),(1122,198),(1130,200),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1277,224)]
theorem paidJ131K3 : PrimeHeightJob row job131 (job131.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K3
def capsJ131K4 : List (ℕ×ℕ) := [(1068,189),(1080,191),(1092,193),(1106,195),(1122,198),(1134,201),(1148,203),(1164,205),(1186,208),(1202,212),(1212,213)]
theorem paidJ131K4 : PrimeHeightJob row job131 (job131.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K4
end ClosedCusp.HighWheel.CommonWheel254At60

namespace ClosedCusp.HighWheel.CommonWheel254At60
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(127,3),(127,4),(128,0),(128,1),(128,2),(130,3),(130,4),(131,0),(131,1),(131,2),(131,3),(131,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job127=b := Option.some.inj jb
    subst b
    change job127.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ127K3
  rcases hp with rfl | hp
  · have e : job127=b := Option.some.inj jb
    subst b
    change job127.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ127K4
  rcases hp with rfl | hp
  · have e : job128=b := Option.some.inj jb
    subst b
    change job128.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ128K0
  rcases hp with rfl | hp
  · have e : job128=b := Option.some.inj jb
    subst b
    change job128.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ128K1
  rcases hp with rfl | hp
  · have e : job128=b := Option.some.inj jb
    subst b
    change job128.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ128K2
  rcases hp with rfl | hp
  · have e : job130=b := Option.some.inj jb
    subst b
    change job130.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ130K3
  rcases hp with rfl | hp
  · have e : job130=b := Option.some.inj jb
    subst b
    change job130.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ130K4
  rcases hp with rfl | hp
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K0
  rcases hp with rfl | hp
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K1
  rcases hp with rfl | hp
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K2
  rcases hp with rfl | hp
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K3
  subst pair
  have e : job131=b := Option.some.inj jb
  subst b
  change job131.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ131K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At60

namespace ClosedCusp.HighWheel.CommonWheel254At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ131K5 : List (ℕ×ℕ) := [(1056,188),(1068,189),(1080,191),(1098,194),(1116,197),(1130,200),(1148,203),(1172,206),(1178,207)]
theorem paidJ131K5 : PrimeHeightJob row job131 (job131.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K5
def capsJ132K0 : List (ℕ×ℕ) := [(1036,185),(1046,186),(1056,188),(1068,189),(1084,192),(1098,194),(1116,197),(1130,200),(1148,203),(1164,205)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1143,203)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
def capsJ132K2 : List (ℕ×ℕ) := [(936,168),(952,170),(968,173),(990,176),(1010,180),(1026,184),(1050,187),(1080,191)]
theorem paidJ132K2 : PrimeHeightJob row job132 (job132.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K2
def capsJ132K3 : List (ℕ×ℕ) := [(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1022,183)]
theorem paidJ132K3 : PrimeHeightJob row job132 (job132.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K3
def capsJ132K4 : List (ℕ×ℕ) := [(886,160),(890,161),(900,162),(908,164),(930,166),(952,170),(976,174),(994,177)]
theorem paidJ132K4 : PrimeHeightJob row job132 (job132.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K4
def capsJ133K0 : List (ℕ×ℕ) := [(886,160),(900,162),(908,164),(930,166),(952,170),(976,174)]
theorem paidJ133K0 : PrimeHeightJob row job133 (job133.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K0
def capsJ133K1 : List (ℕ×ℕ) := [(828,151),(838,152),(848,154),(852,155),(860,156),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(966,172)]
theorem paidJ133K1 : PrimeHeightJob row job133 (job133.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K1
def capsJ133K2 : List (ℕ×ℕ) := [(792,144),(806,146),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(923,166)]
theorem paidJ133K2 : PrimeHeightJob row job133 (job133.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K2
def capsJ133K3 : List (ℕ×ℕ) := [(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(864,157)]
theorem paidJ133K3 : PrimeHeightJob row job133 (job133.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K3
def capsJ133K4 : List (ℕ×ℕ) := [(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153)]
theorem paidJ133K4 : PrimeHeightJob row job133 (job133.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K4
def capsJ133K5 : List (ℕ×ℕ) := [(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150)]
theorem paidJ133K5 : PrimeHeightJob row job133 (job133.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K5
end ClosedCusp.HighWheel.CommonWheel254At72

namespace ClosedCusp.HighWheel.CommonWheel254At72
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(131,5),(132,0),(132,1),(132,2),(132,3),(132,4),(133,0),(133,1),(133,2),(133,3),(133,4),(133,5)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K5
  rcases hp with rfl | hp
  · have e : job132=b := Option.some.inj jb
    subst b
    change job132.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ132K0
  rcases hp with rfl | hp
  · have e : job132=b := Option.some.inj jb
    subst b
    change job132.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ132K1
  rcases hp with rfl | hp
  · have e : job132=b := Option.some.inj jb
    subst b
    change job132.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ132K2
  rcases hp with rfl | hp
  · have e : job132=b := Option.some.inj jb
    subst b
    change job132.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ132K3
  rcases hp with rfl | hp
  · have e : job132=b := Option.some.inj jb
    subst b
    change job132.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ132K4
  rcases hp with rfl | hp
  · have e : job133=b := Option.some.inj jb
    subst b
    change job133.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ133K0
  rcases hp with rfl | hp
  · have e : job133=b := Option.some.inj jb
    subst b
    change job133.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ133K1
  rcases hp with rfl | hp
  · have e : job133=b := Option.some.inj jb
    subst b
    change job133.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ133K2
  rcases hp with rfl | hp
  · have e : job133=b := Option.some.inj jb
    subst b
    change job133.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ133K3
  rcases hp with rfl | hp
  · have e : job133=b := Option.some.inj jb
    subst b
    change job133.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ133K4
  subst pair
  have e : job133=b := Option.some.inj jb
  subst b
  change job133.block.steps[5]?=some s at st
  simpa only [st,Option.getD_some] using paidJ133K5
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At72

namespace ClosedCusp.HighWheel.CommonWheel254At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ134K0 : List (ℕ×ℕ) := [(708,130),(714,131),(720,132),(726,133),(732,134),(738,135),(744,136),(756,138),(768,140),(776,142),(788,143),(806,146),(810,147)]
theorem paidJ134K0 : PrimeHeightJob row job134 (job134.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K0
def capsJ134K1 : List (ℕ×ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(776,142)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ134K2 : List (ℕ×ℕ) := [(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(732,134)]
theorem paidJ134K2 : PrimeHeightJob row job134 (job134.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K2
def capsJ134K3 : List (ℕ×ℕ) := [(634,117),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131)]
theorem paidJ134K3 : PrimeHeightJob row job134 (job134.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K3
def capsJ134K4 : List (ℕ×ℕ) := [(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128)]
theorem paidJ134K4 : PrimeHeightJob row job134 (job134.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K4
def capsJ135K0 : List (ℕ×ℕ) := [(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(673,125)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
def capsJ135K1 : List (ℕ×ℕ) := [(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(656,121)]
theorem paidJ135K1 : PrimeHeightJob row job135 (job135.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K1
def capsJ135K2 : List (ℕ×ℕ) := [(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(620,115)]
theorem paidJ135K2 : PrimeHeightJob row job135 (job135.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K2
def capsJ135K3 : List (ℕ×ℕ) := [(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(604,113)]
theorem paidJ135K3 : PrimeHeightJob row job135 (job135.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K3
def capsJ135K4 : List (ℕ×ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(585,109)]
theorem paidJ135K4 : PrimeHeightJob row job135 (job135.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K4
def capsJ136K0 : List (ℕ×ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(561,106)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ136K1 : List (ℕ×ℕ) := [(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104)]
theorem paidJ136K1 : PrimeHeightJob row job136 (job136.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K1
end ClosedCusp.HighWheel.CommonWheel254At84

namespace ClosedCusp.HighWheel.CommonWheel254At84
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(134,0),(134,1),(134,2),(134,3),(134,4),(135,0),(135,1),(135,2),(135,3),(135,4),(136,0),(136,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K0
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K1
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K2
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K3
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K4
  rcases hp with rfl | hp
  · have e : job135=b := Option.some.inj jb
    subst b
    change job135.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ135K0
  rcases hp with rfl | hp
  · have e : job135=b := Option.some.inj jb
    subst b
    change job135.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ135K1
  rcases hp with rfl | hp
  · have e : job135=b := Option.some.inj jb
    subst b
    change job135.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ135K2
  rcases hp with rfl | hp
  · have e : job135=b := Option.some.inj jb
    subst b
    change job135.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ135K3
  rcases hp with rfl | hp
  · have e : job135=b := Option.some.inj jb
    subst b
    change job135.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ135K4
  rcases hp with rfl | hp
  · have e : job136=b := Option.some.inj jb
    subst b
    change job136.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ136K0
  subst pair
  have e : job136=b := Option.some.inj jb
  subst b
  change job136.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ136K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At84

namespace ClosedCusp.HighWheel.CommonWheel254At96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ136K2 : List (ℕ×ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(523,99)]
theorem paidJ136K2 : PrimeHeightJob row job136 (job136.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K2
def capsJ136K3 : List (ℕ×ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(510,96)]
theorem paidJ136K3 : PrimeHeightJob row job136 (job136.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K3
def capsJ136K4 : List (ℕ×ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(496,94)]
theorem paidJ136K4 : PrimeHeightJob row job136 (job136.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K4
def capsJ136K5 : List (ℕ×ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89)]
theorem paidJ136K5 : PrimeHeightJob row job136 (job136.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K5
def capsJ137K0 : List (ℕ×ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ137K1 : List (ℕ×ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(442,85)]
theorem paidJ137K1 : PrimeHeightJob row job137 (job137.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K1
def capsJ137K2 : List (ℕ×ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82)]
theorem paidJ137K2 : PrimeHeightJob row job137 (job137.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K2
def capsJ137K3 : List (ℕ×ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(420,79)]
theorem paidJ137K3 : PrimeHeightJob row job137 (job137.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K3
def capsJ137K4 : List (ℕ×ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76)]
theorem paidJ137K4 : PrimeHeightJob row job137 (job137.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K4
def capsJ138K0 : List (ℕ×ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
def capsJ138K1 : List (ℕ×ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(374,72)]
theorem paidJ138K1 : PrimeHeightJob row job138 (job138.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K1
def capsJ138K2 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(364,70)]
theorem paidJ138K2 : PrimeHeightJob row job138 (job138.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K2
end ClosedCusp.HighWheel.CommonWheel254At96

namespace ClosedCusp.HighWheel.CommonWheel254At96
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(136,2),(136,3),(136,4),(136,5),(137,0),(137,1),(137,2),(137,3),(137,4),(138,0),(138,1),(138,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job136=b := Option.some.inj jb
    subst b
    change job136.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ136K2
  rcases hp with rfl | hp
  · have e : job136=b := Option.some.inj jb
    subst b
    change job136.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ136K3
  rcases hp with rfl | hp
  · have e : job136=b := Option.some.inj jb
    subst b
    change job136.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ136K4
  rcases hp with rfl | hp
  · have e : job136=b := Option.some.inj jb
    subst b
    change job136.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ136K5
  rcases hp with rfl | hp
  · have e : job137=b := Option.some.inj jb
    subst b
    change job137.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ137K0
  rcases hp with rfl | hp
  · have e : job137=b := Option.some.inj jb
    subst b
    change job137.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ137K1
  rcases hp with rfl | hp
  · have e : job137=b := Option.some.inj jb
    subst b
    change job137.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ137K2
  rcases hp with rfl | hp
  · have e : job137=b := Option.some.inj jb
    subst b
    change job137.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ137K3
  rcases hp with rfl | hp
  · have e : job137=b := Option.some.inj jb
    subst b
    change job137.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ137K4
  rcases hp with rfl | hp
  · have e : job138=b := Option.some.inj jb
    subst b
    change job138.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ138K0
  rcases hp with rfl | hp
  · have e : job138=b := Option.some.inj jb
    subst b
    change job138.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ138K1
  subst pair
  have e : job138=b := Option.some.inj jb
  subst b
  change job138.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ138K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At96

namespace ClosedCusp.HighWheel.CommonWheel254At108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ138K3 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(353,68)]
theorem paidJ138K3 : PrimeHeightJob row job138 (job138.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K3
def capsJ138K4 : List (ℕ×ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(334,65)]
theorem paidJ138K4 : PrimeHeightJob row job138 (job138.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K4
def capsJ139K0 : List (ℕ×ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ139K1 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(317,62)]
theorem paidJ139K1 : PrimeHeightJob row job139 (job139.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K1
def capsJ139K2 : List (ℕ×ℕ) := [(278,56),(288,57),(300,59),(307,61)]
theorem paidJ139K2 : PrimeHeightJob row job139 (job139.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K2
def capsJ139K3 : List (ℕ×ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59)]
theorem paidJ139K3 : PrimeHeightJob row job139 (job139.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K3
def capsJ139K4 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(285,57)]
theorem paidJ139K4 : PrimeHeightJob row job139 (job139.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K4
def capsJ140K0 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ140K1 : List (ℕ×ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(268,54)]
theorem paidJ140K1 : PrimeHeightJob row job140 (job140.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K1
def capsJ140K2 : List (ℕ×ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52)]
theorem paidJ140K2 : PrimeHeightJob row job140 (job140.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K2
def capsJ140K3 : List (ℕ×ℕ) := [(230,47),(240,48),(252,51),(253,52)]
theorem paidJ140K3 : PrimeHeightJob row job140 (job140.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K3
def capsJ140K4 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47),(240,48)]
theorem paidJ140K4 : PrimeHeightJob row job140 (job140.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K4
end ClosedCusp.HighWheel.CommonWheel254At108

namespace ClosedCusp.HighWheel.CommonWheel254At108
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(138,3),(138,4),(139,0),(139,1),(139,2),(139,3),(139,4),(140,0),(140,1),(140,2),(140,3),(140,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job138=b := Option.some.inj jb
    subst b
    change job138.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ138K3
  rcases hp with rfl | hp
  · have e : job138=b := Option.some.inj jb
    subst b
    change job138.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ138K4
  rcases hp with rfl | hp
  · have e : job139=b := Option.some.inj jb
    subst b
    change job139.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ139K0
  rcases hp with rfl | hp
  · have e : job139=b := Option.some.inj jb
    subst b
    change job139.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ139K1
  rcases hp with rfl | hp
  · have e : job139=b := Option.some.inj jb
    subst b
    change job139.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ139K2
  rcases hp with rfl | hp
  · have e : job139=b := Option.some.inj jb
    subst b
    change job139.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ139K3
  rcases hp with rfl | hp
  · have e : job139=b := Option.some.inj jb
    subst b
    change job139.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ139K4
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K0
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K1
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K2
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K3
  subst pair
  have e : job140=b := Option.some.inj jb
  subst b
  change job140.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ140K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At108

namespace ClosedCusp.HighWheel.CommonWheel254At120
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ140K5 : List (ℕ×ℕ) := [(212,44),(216,45),(218,46),(227,47)]
theorem paidJ140K5 : PrimeHeightJob row job140 (job140.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K5
def capsJ141K0 : List (ℕ×ℕ) := [(210,43),(216,45),(218,46),(227,47)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(200,42),(210,43),(216,45),(218,46),(222,47)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ141K2 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(210,43),(214,45)]
theorem paidJ141K2 : PrimeHeightJob row job141 (job141.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K2
def capsJ141K3 : List (ℕ×ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(202,43)]
theorem paidJ141K3 : PrimeHeightJob row job141 (job141.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K3
def capsJ141K4 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(191,41)]
theorem paidJ141K4 : PrimeHeightJob row job141 (job141.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K4
def capsJ142K0 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ142K1 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38),(186,39)]
theorem paidJ142K1 : PrimeHeightJob row job142 (job142.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K1
def capsJ142K2 : List (ℕ×ℕ) := [(162,35),(168,36),(176,37),(181,38)]
theorem paidJ142K2 : PrimeHeightJob row job142 (job142.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K2
def capsJ142K3 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36),(171,37)]
theorem paidJ142K3 : PrimeHeightJob row job142 (job142.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K3
def capsJ142K4 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(162,35)]
theorem paidJ142K4 : PrimeHeightJob row job142 (job142.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K4
def capsJ142K5 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34)]
theorem paidJ142K5 : PrimeHeightJob row job142 (job142.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K5
end ClosedCusp.HighWheel.CommonWheel254At120

namespace ClosedCusp.HighWheel.CommonWheel254At120
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(140,5),(141,0),(141,1),(141,2),(141,3),(141,4),(142,0),(142,1),(142,2),(142,3),(142,4),(142,5)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K5
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K0
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K1
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K2
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K3
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K4
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K0
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K1
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K2
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K3
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K4
  subst pair
  have e : job142=b := Option.some.inj jb
  subst b
  change job142.block.steps[5]?=some s at st
  simpa only [st,Option.getD_some] using paidJ142K5
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At120

namespace ClosedCusp.HighWheel.CommonWheel254At132
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ143K0 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33),(158,34)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(152,32),(154,33)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ143K2 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(145,31)]
theorem paidJ143K2 : PrimeHeightJob row job143 (job143.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K2
def capsJ143K3 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(138,30)]
theorem paidJ143K3 : PrimeHeightJob row job143 (job143.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K3
def capsJ143K4 : List (ℕ×ℕ) := [(126,27),(130,28),(134,29)]
theorem paidJ143K4 : PrimeHeightJob row job143 (job143.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K4
def capsJ144K0 : List (ℕ×ℕ) := [(126,27),(130,28)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ144K1 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27),(130,28)]
theorem paidJ144K1 : PrimeHeightJob row job144 (job144.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K1
def capsJ144K2 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(123,27)]
theorem paidJ144K2 : PrimeHeightJob row job144 (job144.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K2
def capsJ144K3 : List (ℕ×ℕ) := [(110,24),(114,25),(117,26)]
theorem paidJ144K3 : PrimeHeightJob row job144 (job144.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K3
def capsJ144K4 : List (ℕ×ℕ) := [(110,24),(114,25)]
theorem paidJ144K4 : PrimeHeightJob row job144 (job144.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K4
def capsJ144K5 : List (ℕ×ℕ) := [(110,24)]
theorem paidJ144K5 : PrimeHeightJob row job144 (job144.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K5
def capsJ145K0 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
end ClosedCusp.HighWheel.CommonWheel254At132

namespace ClosedCusp.HighWheel.CommonWheel254At132
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(143,0),(143,1),(143,2),(143,3),(143,4),(144,0),(144,1),(144,2),(144,3),(144,4),(144,5),(145,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job143=b := Option.some.inj jb
    subst b
    change job143.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ143K0
  rcases hp with rfl | hp
  · have e : job143=b := Option.some.inj jb
    subst b
    change job143.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ143K1
  rcases hp with rfl | hp
  · have e : job143=b := Option.some.inj jb
    subst b
    change job143.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ143K2
  rcases hp with rfl | hp
  · have e : job143=b := Option.some.inj jb
    subst b
    change job143.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ143K3
  rcases hp with rfl | hp
  · have e : job143=b := Option.some.inj jb
    subst b
    change job143.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ143K4
  rcases hp with rfl | hp
  · have e : job144=b := Option.some.inj jb
    subst b
    change job144.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ144K0
  rcases hp with rfl | hp
  · have e : job144=b := Option.some.inj jb
    subst b
    change job144.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ144K1
  rcases hp with rfl | hp
  · have e : job144=b := Option.some.inj jb
    subst b
    change job144.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ144K2
  rcases hp with rfl | hp
  · have e : job144=b := Option.some.inj jb
    subst b
    change job144.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ144K3
  rcases hp with rfl | hp
  · have e : job144=b := Option.some.inj jb
    subst b
    change job144.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ144K4
  rcases hp with rfl | hp
  · have e : job144=b := Option.some.inj jb
    subst b
    change job144.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ144K5
  subst pair
  have e : job145=b := Option.some.inj jb
  subst b
  change job145.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ145K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At132

namespace ClosedCusp.HighWheel.CommonWheel254At144
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row254
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ145K1 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ145K2 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ145K2 : PrimeHeightJob row job145 (job145.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K2
def capsJ145K3 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ145K3 : PrimeHeightJob row job145 (job145.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K3
def capsJ145K4 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem paidJ145K4 : PrimeHeightJob row job145 (job145.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K4
def capsJ156K1 : List (ℕ×ℕ) := [(14,5)]
theorem paidJ156K1 : PrimeHeightJob row job156 (job156.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K1
def capsJ157K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K1 : PrimeHeightJob row job157 (job157.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K1
def capsJ157K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K2 : PrimeHeightJob row job157 (job157.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K2
def capsJ157K3 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K3 : PrimeHeightJob row job157 (job157.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K3
def capsJ157K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K4 : PrimeHeightJob row job157 (job157.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K4
def capsJ158K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ158K0 : PrimeHeightJob row job158 (job158.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ158K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ158K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl .leaf
    job158 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ158K0
def capsJ158K1 : List (ℕ×ℕ) := [(10,4)]
theorem paidJ158K1 : PrimeHeightJob row job158 (job158.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ158K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ158K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 258 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job158 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ158K1
end ClosedCusp.HighWheel.CommonWheel254At144

namespace ClosedCusp.HighWheel.CommonWheel254At144
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(145,1),(145,2),(145,3),(145,4),(156,1),(157,1),(157,2),(157,3),(157,4),(158,0),(158,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K1
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K2
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K3
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K4
  rcases hp with rfl | hp
  · have e : job156=b := Option.some.inj jb
    subst b
    change job156.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ156K1
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K1
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K2
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K3
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K4
  rcases hp with rfl | hp
  · have e : job158=b := Option.some.inj jb
    subst b
    change job158.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ158K0
  subst pair
  have e : job158=b := Option.some.inj jb
  subst b
  change job158.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ158K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel254At144

namespace ClosedCusp.CommonWheel254All
open LegendreP2.Skeleton ActualS8Row254
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel254At0.indices, HighWheel.CommonWheel254At12.indices, HighWheel.CommonWheel254At24.indices, HighWheel.CommonWheel254At36.indices, HighWheel.CommonWheel254At48.indices, HighWheel.CommonWheel254At60.indices, HighWheel.CommonWheel254At72.indices, HighWheel.CommonWheel254At84.indices, HighWheel.CommonWheel254At96.indices, HighWheel.CommonWheel254At108.indices, HighWheel.CommonWheel254At120.indices, HighWheel.CommonWheel254At132.indices, HighWheel.CommonWheel254At144.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At72.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At84.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At96.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At108.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At120.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel254At132.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel254At144.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel254All
