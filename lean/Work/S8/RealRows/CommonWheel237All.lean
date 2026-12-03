import RowWheel
import S8.RealRows.ActualS8Row237
import Caps73u4
import CapsGroup113
import CapsGroup127
import S8.RealRows.Remainder
import Caps67u4
import Caps73u1
import Caps67u1
import CapsGroup109
import CapsGroup97
namespace ClosedCusp.HighWheel.CommonWheel237At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ79K5 : List (ℕ×ℕ) := [(21992,3158),(22164,3179),(22332,3202),(22520,3229),(22604,3243),(22716,3255),(22860,3274),(22900,3279),(23016,3294),(23148,3308),(23168,3313),(23280,3329),(23424,3344),(23444,3347),(23520,3355),(23584,3365),(23696,3377),(23820,3395),(23848,3400),(23964,3412),(24052,3426),(24060,3427),(24220,3444),(24288,3452),(24368,3466),(24528,3486),(24696,3510),(24772,3519),(24852,3529),(24996,3550),(25068,3560),(25232,3584),(25448,3614),(25512,3624),(25752,3654),(25980,3685),(26088,3697)]
theorem paidJ79K5 : PrimeHeightJob row job79 (job79.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K5 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K5.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K5
def capsJ79K6 : List (ℕ×ℕ) := [(20916,3013),(21072,3035),(21228,3054),(21260,3057),(21376,3074),(21460,3086),(21492,3093),(21520,3098),(21640,3110),(21676,3114),(21696,3116),(21804,3131),(21816,3133),(21864,3139),(21908,3145),(21924,3148),(21980,3155),(22056,3166),(22064,3168),(22164,3179),(22208,3184),(22292,3196),(22392,3207),(22432,3214),(22480,3222),(22524,3230),(22548,3235),(22556,3237),(22592,3240),(22604,3243),(22684,3250),(22716,3255),(22760,3262),(22824,3270),(22900,3279),(22988,3292),(22992,3293),(23016,3294),(23132,3306),(23148,3308),(23168,3313),(23232,3319),(23260,3325),(23280,3329),(23392,3340),(23424,3344),(23492,3351),(23536,3357),(23580,3363),(23604,3367),(23696,3377),(23848,3400),(23964,3412),(24060,3427),(24120,3433),(24304,3457),(24528,3486),(24684,3508)]
theorem paidJ79K6 : PrimeHeightJob row job79 (job79.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K6 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K6.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K6
def capsJ79K7 : List (ℕ×ℕ) := [(20312,2939),(20400,2951),(20508,2964),(20616,2978),(20764,2993),(20932,3017),(20948,3020),(21064,3032),(21120,3041),(21196,3050),(21328,3067),(21396,3078),(21480,3089),(21560,3102),(21660,3111),(21664,3113),(21780,3128),(21816,3133),(21864,3139),(21984,3156),(21992,3158),(22056,3166),(22092,3171),(22208,3184),(22292,3196),(22332,3202),(22392,3207),(22480,3222),(22548,3235),(22604,3243),(22684,3250),(22760,3262),(22860,3274),(22976,3290),(23132,3306),(23280,3329),(23424,3344)]
theorem paidJ79K7 : PrimeHeightJob row job79 (job79.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K7 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K7.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K7
def capsJ79K8 : List (ℕ×ℕ) := [(19844,2871),(19940,2888),(20076,2901),(20208,2923),(20316,2940),(20376,2948),(20448,2957),(20548,2968),(20612,2977),(20652,2982),(20764,2993),(20812,3001),(20856,3008),(20916,3013),(21032,3028),(21072,3035),(21136,3043),(21260,3057),(21376,3074),(21460,3086),(21492,3093),(21640,3110),(21660,3111),(21740,3122),(21804,3131),(21816,3133),(21908,3145),(21980,3155),(21992,3158),(22092,3171),(22164,3179),(22208,3184),(22332,3202),(22476,3221),(22592,3240),(22716,3255),(22824,3270)]
theorem paidJ79K8 : PrimeHeightJob row job79 (job79.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K8 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K8.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K8
def capsJ79K9 : List (ℕ×ℕ) := [(18848,2736),(18960,2756),(19128,2772),(19284,2797),(19408,2813),(19428,2817),(19476,2827),(19564,2837),(19596,2841),(19668,2851),(19800,2865),(19812,2867),(19940,2888),(20016,2893),(20092,2906),(20104,2908),(20188,2920),(20228,2926),(20280,2933),(20368,2946),(20372,2947),(20376,2948),(20472,2958),(20540,2966),(20580,2972),(20616,2978),(20680,2985),(20768,2994),(20776,2995),(20820,3002),(20844,3007),(20920,3014),(20964,3021),(20992,3023),(21040,3030),(21116,3040),(21260,3057),(21328,3067),(21396,3078),(21536,3099),(21636,3108),(21828,3134),(21996,3159),(22220,3186),(22312,3199)]
theorem paidJ79K9 : PrimeHeightJob row job79 (job79.block.steps[9]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K9 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K9.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K9
def capsJ79K10 : List (ℕ×ℕ) := [(17900,2609),(18004,2624),(18132,2639),(18244,2656),(18416,2675),(18440,2679),(18544,2695),(18572,2699),(18640,2709),(18752,2722),(18760,2724),(18868,2742),(18908,2748),(18928,2751),(18972,2758),(19008,2763),(19068,2769),(19128,2772),(19184,2778),(19276,2795),(19280,2796),(19308,2799),(19384,2809),(19440,2818),(19464,2824),(19472,2826),(19480,2828),(19488,2829),(19504,2831),(19528,2833),(19540,2835),(19568,2838),(19596,2841),(19628,2845),(19664,2850),(19708,2856),(19740,2859),(19760,2863),(19780,2864),(19824,2869),(19880,2876),(19884,2877),(19896,2880),(19940,2888),(20040,2896),(20132,2911),(20172,2917),(20208,2923),(20280,2933),(20312,2939),(20356,2944),(20448,2957),(20484,2960),(20500,2962),(20552,2969),(20656,2983),(20808,3000),(20964,3021),(21116,3040)]
theorem paidJ79K10 : PrimeHeightJob row job79 (job79.block.steps[10]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K10 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K10.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K10
def capsJ79K11 : List (ℕ×ℕ) := [(17376,2540),(17404,2543),(17444,2549),(17496,2555),(17532,2562),(17588,2568),(17648,2576),(17700,2584),(17736,2591),(17796,2598),(17848,2605),(17916,2613),(18004,2624),(18112,2637),(18220,2653),(18340,2669),(18440,2679),(18452,2682),(18496,2686),(18528,2692),(18564,2697),(18572,2699),(18604,2703),(18636,2708),(18640,2709),(18652,2712),(18660,2713),(18688,2716),(18736,2720),(18800,2727),(18816,2730),(18844,2735),(18880,2743),(18892,2745),(18908,2748),(18932,2752),(18960,2756),(18984,2759),(19008,2763),(19056,2767),(19160,2774),(19228,2788),(19308,2799),(19392,2810),(19460,2823),(19524,2832),(19596,2841),(19664,2850),(19748,2862),(19868,2874),(19956,2891),(20040,2896)]
theorem paidJ79K11 : PrimeHeightJob row job79 (job79.block.steps[11]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K11 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K11.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K11
def capsJ79K12 : List (ℕ×ℕ) := [(16944,2484),(16980,2490),(17020,2495),(17072,2500),(17140,2509),(17236,2519),(17320,2533),(17404,2543),(17448,2550),(17500,2556),(17532,2562),(17588,2568),(17620,2571),(17648,2576),(17700,2584),(17720,2589),(17736,2591),(17796,2598),(17840,2604),(17848,2605),(17896,2608),(17916,2613),(17972,2619),(18004,2624),(18044,2629),(18100,2634),(18112,2637),(18156,2642),(18188,2649),(18220,2653),(18244,2656),(18300,2664),(18340,2669),(18416,2675),(18436,2678),(18504,2688),(18528,2692),(18540,2694),(18572,2699),(18604,2703),(18624,2705),(18636,2708),(18660,2713),(18688,2716),(18736,2720),(18800,2727),(18844,2735),(18856,2737),(18892,2745),(18924,2750),(18932,2752),(18956,2755),(18984,2759),(19008,2763),(19056,2767),(19160,2774),(19228,2788),(19308,2799),(19404,2811),(19468,2825),(19528,2833)]
theorem paidJ79K12 : PrimeHeightJob row job79 (job79.block.steps[12]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K12 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K12.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K12
def capsJ79K13 : List (ℕ×ℕ) := [(16104,2370),(16176,2378),(16228,2388),(16304,2396),(16392,2407),(16472,2419),(16564,2432),(16608,2438),(16652,2445),(16696,2451),(16764,2457),(16772,2459),(16840,2468),(16888,2476),(16908,2479),(16968,2487),(17016,2494),(17044,2498),(17068,2499),(17092,2504),(17136,2508),(17140,2509),(17192,2513),(17260,2523),(17320,2533),(17368,2538),(17376,2540),(17436,2547),(17448,2550),(17516,2558),(17524,2560),(17576,2565),(17620,2571),(17652,2577),(17656,2578),(17684,2581),(17700,2584),(17712,2587),(17736,2591),(17764,2594),(17776,2597),(17796,2598),(17836,2603),(17896,2608),(17900,2609),(17936,2617),(17964,2617),(18028,2626),(18032,2628),(18128,2638),(18164,2645),(18216,2652),(18316,2665),(18440,2679),(18484,2685),(18564,2697),(18688,2716),(18840,2734),(18960,2756),(19056,2767)]
theorem paidJ79K13 : PrimeHeightJob row job79 (job79.block.steps[13]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K13 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K13.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K13
def capsJ79K14 : List (ℕ×ℕ) := [(15328,2265),(15420,2276),(15520,2289),(15560,2295),(15628,2305),(15712,2315),(15736,2319),(15780,2325),(15800,2330),(15848,2336),(15892,2343),(15920,2346),(15972,2353),(16000,2356),(16052,2364),(16092,2369),(16176,2378),(16200,2382),(16212,2385),(16224,2387),(16228,2388),(16252,2391),(16300,2395),(16308,2397),(16392,2407),(16396,2408),(16440,2414),(16448,2417),(16500,2422),(16528,2427),(16556,2431),(16580,2433),(16596,2435),(16648,2444),(16668,2447),(16684,2450),(16708,2453),(16732,2454),(16768,2458),(16784,2461),(16828,2466),(16860,2470),(16868,2472),(16912,2480),(16944,2484),(16952,2485),(16968,2487),(16976,2489),(17008,2492),(17012,2493),(17044,2498),(17048,2499),(17080,2502),(17128,2507),(17148,2510),(17192,2513),(17208,2515),(17240,2520),(17284,2527),(17288,2527),(17296,2528),(17376,2540),(17412,2544),(17436,2547),(17444,2549),(17532,2562),(17560,2563),(17640,2573),(17648,2576),(17736,2591),(17772,2596),(17800,2599),(17848,2605),(18000,2622),(18064,2630)]
theorem paidJ79K14 : PrimeHeightJob row job79 (job79.block.steps[14]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K14 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K14.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K14
def capsJ79K15 : List (ℕ×ℕ) := [(14916,2211),(14948,2218),(15000,2223),(15052,2231),(15108,2238),(15192,2246),(15280,2260),(15360,2270),(15396,2273),(15420,2276),(15468,2285),(15524,2290),(15556,2294),(15664,2307),(15676,2309),(15708,2314),(15760,2323),(15800,2330),(15840,2334),(15848,2336),(15884,2341),(15928,2348),(15932,2349),(15972,2353),(16036,2360),(16104,2370),(16176,2378),(16252,2391),(16260,2392),(16304,2396),(16348,2401),(16396,2408),(16440,2414),(16500,2422),(16552,2430),(16560,2431),(16620,2440),(16652,2445),(16676,2449),(16764,2457),(16860,2470),(16944,2484),(17040,2496),(17148,2510)]
theorem paidJ79K15 : PrimeHeightJob row job79 (job79.block.steps[15]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K15 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K15.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K15
def capsJ79K16 : List (ℕ×ℕ) := [(14564,2162),(14672,2174),(14784,2190),(14860,2203),(14872,2205),(14928,2214),(14980,2219),(15000,2223),(15040,2229),(15060,2232),(15092,2236),(15104,2238),(15168,2244),(15192,2246),(15204,2248),(15272,2258),(15280,2260),(15316,2263),(15340,2268),(15396,2273),(15428,2278),(15516,2288),(15520,2289),(15552,2293),(15588,2301),(15628,2305),(15632,2306),(15692,2312),(15712,2315),(15756,2321),(15772,2324),(15824,2332),(15852,2337),(15876,2339),(15884,2341),(15896,2344),(15936,2350),(15948,2352),(15984,2354),(16000,2356),(16040,2361),(16056,2365),(16084,2368),(16132,2372),(16148,2375),(16184,2380),(16200,2382),(16228,2388),(16300,2395),(16380,2405),(16412,2410),(16444,2416),(16500,2422),(16528,2427),(16620,2440),(16708,2453)]
theorem paidJ79K16 : PrimeHeightJob row job79 (job79.block.steps[16]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K16 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K16.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K16
end ClosedCusp.HighWheel.CommonWheel237At0

namespace ClosedCusp.HighWheel.CommonWheel237At0
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(79,5),(79,6),(79,7),(79,8),(79,9),(79,10),(79,11),(79,12),(79,13),(79,14),(79,15),(79,16)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K5
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[6]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K6
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[7]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K7
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[8]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K8
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[9]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K9
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[10]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K10
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[11]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K11
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[12]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K12
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[13]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K13
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[14]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K14
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[15]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K15
  subst pair
  have e : job79=b := Option.some.inj jb
  subst b
  change job79.block.steps[16]?=some s at st
  simpa only [st,Option.getD_some] using paidJ79K16
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At0

namespace ClosedCusp.HighWheel.CommonWheel237At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ79K17 : List (ℕ×ℕ) := [(13972,2078),(14076,2092),(14180,2105),(14184,2106),(14260,2118),(14312,2123),(14360,2130),(14368,2132),(14440,2143),(14460,2146),(14508,2154),(14544,2160),(14564,2162),(14580,2165),(14644,2172),(14672,2174),(14676,2175),(14700,2179),(14704,2181),(14708,2182),(14772,2188),(14784,2190),(14796,2193),(14840,2198),(14860,2203),(14872,2205),(14916,2211),(14924,2213),(14928,2214),(14940,2216),(14980,2219),(15000,2223),(15008,2225),(15040,2229),(15060,2232),(15092,2236),(15096,2237),(15120,2240),(15168,2244),(15192,2246),(15204,2248),(15216,2251),(15264,2256),(15280,2260),(15320,2264),(15336,2267),(15340,2268),(15396,2273),(15400,2274),(15428,2278),(15448,2280),(15464,2284),(15488,2287),(15520,2289),(15552,2293),(15584,2300),(15588,2301),(15628,2305),(15632,2306),(15672,2308),(15724,2318),(15756,2321),(15820,2331),(15824,2332),(15884,2341),(15920,2346),(15948,2352),(16040,2361),(16048,2363),(16148,2375),(16252,2391),(16300,2395)]
theorem paidJ79K17 : PrimeHeightJob row job79 (job79.block.steps[17]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K17 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K17.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K17
def capsJ80K0 : List (ℕ×ℕ) := [(13864,2063),(13968,2077),(14052,2090),(14076,2092),(14100,2096),(14168,2103),(14252,2117),(14284,2119),(14308,2122),(14340,2128),(14432,2142),(14440,2143),(14496,2153),(14508,2154),(14572,2164),(14644,2172),(14672,2174),(14704,2181),(14708,2182),(14784,2190),(14848,2199),(14852,2201),(14884,2207),(14916,2211),(14924,2213),(14948,2218),(15000,2223),(15040,2229),(15060,2232),(15092,2236),(15148,2241),(15204,2248),(15264,2256),(15272,2258),(15316,2263),(15332,2266),(15360,2270),(15420,2276),(15468,2285),(15552,2293),(15584,2300)]
theorem paidJ80K0 : PrimeHeightJob row job80 (job80.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K0
def capsJ80K1 : List (ℕ×ℕ) := [(13128,1962),(13176,1971),(13232,1978),(13312,1986),(13368,1997),(13440,2005),(13500,2014),(13536,2017),(13552,2020),(13612,2028),(13648,2032),(13680,2037),(13740,2047),(13748,2049),(13816,2056),(13872,2064),(13876,2065),(13896,2067),(13920,2070),(13960,2076),(13980,2079),(14000,2082),(14024,2086),(14076,2092),(14124,2100),(14172,2104),(14184,2106),(14188,2107),(14240,2115),(14284,2119),(14308,2122),(14320,2124),(14340,2128),(14368,2132),(14396,2136),(14404,2137),(14428,2141),(14432,2142),(14460,2146),(14476,2150),(14496,2153),(14520,2156),(14540,2159),(14564,2162),(14584,2166),(14596,2168),(14604,2169),(14644,2172),(14672,2174),(14688,2178),(14732,2184),(14772,2188),(14784,2190),(14840,2198),(14860,2203),(14884,2207),(14924,2213),(14944,2217),(14948,2218),(15000,2223),(15012,2226),(15052,2231),(15108,2238),(15192,2246),(15276,2259),(15384,2272),(15456,2281)]
theorem paidJ80K1 : PrimeHeightJob row job80 (job80.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K1
def capsJ80K2 : List (ℕ×ℕ) := [(12780,1915),(12824,1921),(12888,1928),(12948,1937),(13020,1947),(13088,1957),(13156,1966),(13160,1967),(13180,1972),(13200,1975),(13232,1978),(13292,1983),(13324,1988),(13344,1991),(13384,2000),(13408,2003),(13440,2005),(13472,2008),(13500,2014),(13516,2016),(13540,2018),(13584,2023),(13620,2029),(13664,2035),(13668,2036),(13688,2041),(13716,2045),(13744,2048),(13748,2049),(13788,2053),(13844,2060),(13860,2061),(13900,2068),(13920,2070),(13948,2073),(13968,2077),(13980,2079),(14000,2082),(14016,2084),(14024,2086),(14044,2089),(14076,2092),(14080,2094),(14100,2096),(14124,2100),(14168,2103),(14212,2110),(14252,2117),(14284,2119),(14312,2123),(14364,2130),(14420,2139),(14468,2148),(14508,2154),(14552,2161),(14584,2166),(14644,2172),(14672,2174)]
theorem paidJ80K2 : PrimeHeightJob row job80 (job80.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K2
def capsJ80K3 : List (ℕ×ℕ) := [(12484,1874),(12544,1884),(12616,1893),(12660,1897),(12696,1904),(12740,1907),(12804,1916),(12816,1919),(12836,1923),(12904,1930),(12912,1932),(12936,1934),(12960,1941),(12992,1944),(13012,1946),(13028,1949),(13072,1954),(13088,1957),(13112,1960),(13116,1961),(13132,1963),(13176,1971),(13200,1975),(13236,1979),(13288,1982),(13308,1985),(13324,1988),(13364,1996),(13368,1997),(13400,2001),(13424,2004),(13440,2005),(13488,2012),(13492,2013),(13500,2014),(13536,2017),(13584,2023),(13604,2027),(13632,2031),(13680,2037),(13684,2038),(13692,2041),(13716,2045),(13744,2048),(13748,2049),(13776,2052),(13792,2054),(13816,2056),(13824,2058),(13860,2061),(13892,2066),(13908,2069),(13944,2072),(13960,2076),(14016,2084),(14076,2092),(14080,2094),(14100,2096),(14128,2101),(14196,2108),(14288,2119),(14300,2120)]
theorem paidJ80K3 : PrimeHeightJob row job80 (job80.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K3 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K3.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K3
def capsJ80K4 : List (ℕ×ℕ) := [(11844,1787),(11912,1793),(11976,1803),(12052,1812),(12120,1824),(12200,1832),(12224,1835),(12264,1841),(12324,1850),(12368,1860),(12432,1866),(12488,1875),(12508,1879),(12520,1882),(12536,1884),(12560,1885),(12564,1886),(12604,1890),(12628,1896),(12668,1899),(12708,1906),(12760,1912),(12804,1916),(12812,1918),(12816,1919),(12860,1926),(12900,1929),(12936,1934),(12940,1935),(12956,1940),(12964,1942),(12992,1944),(13020,1947),(13028,1949),(13044,1952),(13072,1954),(13096,1959),(13144,1964),(13164,1968),(13172,1969),(13200,1975),(13240,1980),(13248,1981),(13292,1983),(13352,1993),(13356,1994),(13400,2001),(13476,2009),(13480,2010),(13540,2018),(13560,2021),(13648,2032),(13736,2046),(13844,2060),(13948,2073)]
theorem paidJ80K4 : PrimeHeightJob row job80 (job80.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K4 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K4.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K4
def capsJ80K5 : List (ℕ×ℕ) := [(11760,1777),(11768,1780),(11792,1782),(11820,1784),(11888,1790),(11940,1799),(12020,1808),(12096,1820),(12108,1822),(12152,1827),(12212,1834),(12276,1843),(12336,1853),(12396,1862),(12452,1869),(12464,1871),(12480,1873),(12492,1876),(12504,1878),(12516,1880),(12528,1883),(12560,1885),(12604,1890),(12628,1896),(12672,1900),(12740,1907),(12808,1917),(12824,1921),(12844,1923),(12852,1924),(12860,1926),(12900,1929),(12940,1935),(12960,1941),(12984,1944),(13020,1947),(13064,1953),(13096,1959),(13144,1964),(13176,1971),(13200,1975),(13232,1978)]
theorem paidJ80K5 : PrimeHeightJob row job80 (job80.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K5 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K5.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K5
def capsJ81K0 : List (ℕ×ℕ) := [(11240,1703),(11268,1708),(11300,1712),(11340,1716),(11380,1723),(11424,1728),(11464,1736),(11524,1742),(11564,1747),(11584,1752),(11608,1755),(11640,1759),(11648,1761),(11688,1764),(11720,1770),(11724,1771),(11744,1776),(11764,1779),(11772,1781),(11792,1782),(11844,1787),(11900,1791),(11924,1795),(11940,1799),(11944,1801),(11980,1804),(12000,1806),(12040,1809),(12064,1814),(12080,1817),(12084,1818),(12088,1819),(12124,1826),(12196,1831),(12228,1836),(12264,1841),(12268,1842),(12296,1847),(12324,1850),(12336,1853),(12348,1855),(12364,1859),(12396,1862),(12432,1866),(12472,1872),(12504,1878),(12528,1883),(12536,1884),(12564,1886),(12612,1892),(12616,1893),(12668,1899),(12708,1906),(12740,1907),(12804,1916),(12812,1918),(12900,1929),(12964,1942),(13044,1952),(13144,1964),(13148,1965)]
theorem paidJ81K0 : PrimeHeightJob row job81 (job81.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K0
def capsJ82K0 : List (ℕ×ℕ) := [(9676,1480),(9744,1490),(9784,1497),(9812,1501),(9828,1504),(9900,1511),(9944,1517),(9960,1521),(9972,1525),(9976,1527),(10008,1531),(10012,1532),(10056,1536),(10064,1538),(10068,1539),(10080,1540),(10100,1544),(10104,1545),(10120,1548),(10132,1549),(10152,1551),(10168,1553),(10176,1554),(10188,1556),(10204,1558),(10216,1558),(10236,1562),(10276,1566),(10296,1568),(10340,1573),(10348,1574),(10380,1581),(10388,1582),(10424,1586),(10444,1590),(10460,1593),(10480,1596),(10508,1598),(10516,1599),(10568,1604),(10576,1606),(10584,1607),(10616,1612),(10624,1613),(10644,1616),(10672,1619),(10680,1621),(10712,1626),(10716,1627),(10740,1632),(10756,1634),(10772,1637),(10776,1638),(10800,1640),(10836,1645),(10844,1648),(10860,1651),(10888,1653),(10928,1659),(10936,1661),(10960,1662),(10968,1664),(11032,1671),(11076,1680),(11112,1686)]
theorem paidJ82K0 : PrimeHeightJob row job82 (job82.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K0
def capsJ82K2 : List (ℕ×ℕ) := [(9160,1413),(9212,1418),(9240,1421),(9260,1426),(9288,1430),(9320,1434),(9328,1436),(9332,1437),(9352,1440),(9368,1442),(9384,1444),(9404,1445),(9420,1448),(9432,1450),(9436,1451),(9452,1453),(9456,1454),(9480,1456),(9484,1457),(9504,1459),(9508,1460),(9528,1463),(9548,1465),(9568,1468),(9580,1469),(9588,1470),(9632,1475),(9640,1477),(9644,1478),(9664,1479),(9700,1483),(9712,1486),(9744,1490),(9756,1492),(9764,1494),(9784,1497),(9808,1500),(9812,1501),(9820,1503),(9828,1504),(9848,1505),(9880,1508),(9888,1509),(9900,1511),(9952,1519),(9960,1521),(9968,1524),(9984,1528),(9988,1529),(10008,1531),(10016,1533),(10020,1534),(10052,1535),(10056,1536),(10064,1538),(10080,1540),(10084,1542),(10100,1544),(10104,1545),(10108,1546),(10112,1547),(10132,1549),(10152,1551),(10168,1553),(10176,1554),(10188,1556),(10216,1558),(10236,1562),(10252,1564),(10272,1565),(10276,1566),(10328,1572),(10340,1573),(10388,1582),(10408,1583),(10444,1590),(10464,1594)]
theorem paidJ82K2 : PrimeHeightJob row job82 (job82.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K2
def capsJ83K2 : List (ℕ×ℕ) := [(7872,1226),(7920,1232),(7968,1240),(7972,1241),(8020,1247),(8024,1249),(8048,1253),(8060,1255),(8072,1256),(8076,1257),(8080,1259),(8100,1261),(8104,1262),(8116,1263),(8120,1264),(8124,1265),(8140,1267),(8152,1269),(8172,1270),(8176,1271),(8184,1272),(8188,1273),(8196,1275),(8220,1278),(8232,1280),(8240,1282),(8248,1283),(8256,1284),(8260,1285),(8268,1286),(8272,1287),(8288,1288),(8304,1290),(8312,1291),(8320,1291),(8324,1292),(8328,1293),(8332,1294),(8340,1296),(8344,1297),(8372,1298),(8380,1299),(8400,1302),(8408,1305),(8412,1306),(8444,1308),(8448,1309),(8452,1310),(8476,1312),(8480,1313),(8488,1314),(8492,1315),(8496,1316),(8500,1317),(8512,1318),(8520,1319),(8528,1320),(8536,1322),(8540,1323),(8560,1325),(8592,1327),(8600,1328),(8612,1330),(8620,1332),(8624,1333),(8628,1334),(8656,1336),(8664,1337),(8668,1338),(8688,1341),(8704,1344),(8712,1345),(8720,1346),(8732,1349),(8744,1350),(8748,1351),(8752,1352),(8764,1355),(8796,1357),(8800,1358),(8804,1359),(8824,1362),(8832,1364),(8852,1366),(8864,1369),(8872,1371),(8896,1372),(8904,1374),(8932,1379),(8952,1382)]
theorem paidJ83K2 : PrimeHeightJob row job83 (job83.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K2
def capsJ85K0 : List (ℕ×ℕ) := [(5964,941),(5999,947),(6049,954),(6114,964),(6188,973),(6256,981),(6282,987),(6308,990),(6329,993),(6372,1000),(6432,1007),(6480,1017),(6534,1025),(6582,1033),(6640,1040),(6692,1048)]
theorem paidJ85K0 : PrimeHeightJob row job85 (job85.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K0 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K0.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K0
end ClosedCusp.HighWheel.CommonWheel237At12

namespace ClosedCusp.HighWheel.CommonWheel237At12
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(79,17),(80,0),(80,1),(80,2),(80,3),(80,4),(80,5),(81,0),(82,0),(82,2),(83,2),(85,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[17]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K17
  rcases hp with rfl | hp
  · have e : job80=b := Option.some.inj jb
    subst b
    change job80.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ80K0
  rcases hp with rfl | hp
  · have e : job80=b := Option.some.inj jb
    subst b
    change job80.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ80K1
  rcases hp with rfl | hp
  · have e : job80=b := Option.some.inj jb
    subst b
    change job80.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ80K2
  rcases hp with rfl | hp
  · have e : job80=b := Option.some.inj jb
    subst b
    change job80.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ80K3
  rcases hp with rfl | hp
  · have e : job80=b := Option.some.inj jb
    subst b
    change job80.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ80K4
  rcases hp with rfl | hp
  · have e : job80=b := Option.some.inj jb
    subst b
    change job80.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ80K5
  rcases hp with rfl | hp
  · have e : job81=b := Option.some.inj jb
    subst b
    change job81.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ81K0
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K0
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K2
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K2
  subst pair
  have e : job85=b := Option.some.inj jb
  subst b
  change job85.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ85K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At12

namespace ClosedCusp.HighWheel.CommonWheel237At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ85K1 : List (ℕ×ℕ) := [(5775,917),(5810,922),(5876,928),(5944,937),(6020,950),(6092,960),(6119,965),(6172,969),(6246,979),(6308,990),(6336,994),(6410,1004),(6470,1013),(6484,1019),(6560,1029)]
theorem paidJ85K1 : PrimeHeightJob row job85 (job85.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K1
def capsJ85K2 : List (ℕ×ℕ) := [(5502,876),(5558,882),(5622,891),(5698,902),(5762,913),(5790,917),(5820,923),(5836,924),(5882,930),(5942,936),(5944,937),(6002,947),(6040,953),(6060,956),(6136,966),(6230,978),(6330,993),(6405,1004)]
theorem paidJ85K2 : PrimeHeightJob row job85 (job85.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K2 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K2
def capsJ85K3 : List (ℕ×ℕ) := [(5234,837),(5282,845),(5324,852),(5366,859),(5426,866),(5502,876),(5558,882),(5612,888),(5616,889),(5686,900),(5726,906),(5756,912),(5820,923),(5900,933),(5978,946),(6062,958)]
theorem paidJ85K3 : PrimeHeightJob row job85 (job85.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K3 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K3.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K3
def capsJ85K4 : List (ℕ×ℕ) := [(5118,820),(5150,827),(5192,833),(5250,839),(5299,849),(5364,857),(5396,862),(5426,866),(5466,871),(5468,872),(5534,878),(5616,889),(5698,902),(5756,912)]
theorem paidJ85K4 : PrimeHeightJob row job85 (job85.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K4 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K4.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K4
def capsJ86K0 : List (ℕ×ℕ) := [(5102,818),(5138,825),(5186,831),(5238,838),(5292,847),(5348,855),(5352,856),(5370,860),(5402,863),(5446,868),(5496,875),(5570,883),(5629,892)]
theorem paidJ86K0 : PrimeHeightJob row job86 (job86.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K0
def capsJ86K1 : List (ℕ×ℕ) := [(4960,799),(4996,804),(5040,810),(5090,817),(5138,825),(5192,833),(5228,836),(5266,842),(5296,848),(5328,853),(5364,857),(5420,864),(5472,873),(5558,882),(5612,888)]
theorem paidJ86K1 : PrimeHeightJob row job86 (job86.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K1 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K1.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K1
def capsJ86K2 : List (ℕ×ℕ) := [(4714,760),(4734,765),(4746,768),(4772,770),(4790,773),(4806,777),(4838,780),(4878,785),(4924,792),(4944,794),(4956,797),(4960,799),(4970,800),(4974,801),(4980,802),(4984,803),(4996,804),(5000,805),(5010,806),(5026,808),(5042,811),(5066,813),(5090,817),(5102,818),(5124,821),(5138,825),(5176,828),(5180,829),(5190,832),(5222,835),(5266,842),(5299,849),(5348,855),(5396,862),(5462,870)]
theorem paidJ86K2 : PrimeHeightJob row job86 (job86.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K2
def capsJ86K3 : List (ℕ×ℕ) := [(4494,728),(4542,735),(4548,736),(4618,743),(4622,744),(4646,752),(4656,754),(4686,756),(4690,757),(4712,759),(4714,760),(4728,764),(4740,766),(4746,768),(4754,769),(4770,770),(4776,771),(4800,775),(4806,777),(4822,779),(4838,780),(4846,782),(4860,783),(4872,785),(4890,786),(4892,787),(4899,789),(4924,792),(4928,793),(4946,795),(4960,799),(4970,800),(4984,803),(4996,804),(5032,809),(5064,813),(5068,814),(5073,816),(5118,820),(5124,821),(5176,828),(5186,831)]
theorem paidJ86K3 : PrimeHeightJob row job86 (job86.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K3
def capsJ86K4 : List (ℕ×ℕ) := [(4366,708),(4396,713),(4427,717),(4442,723),(4458,725),(4494,728),(4536,734),(4580,740),(4584,741),(4618,743),(4640,749),(4652,753),(4670,755),(4686,756),(4710,758),(4728,764),(4740,766),(4754,769),(4776,771),(4800,775),(4822,779),(4846,782),(4890,786),(4924,792)]
theorem paidJ86K4 : PrimeHeightJob row job86 (job86.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K4
def capsJ86K5 : List (ℕ×ℕ) := [(4340,703),(4386,712),(4430,719),(4452,724),(4494,728),(4542,735),(4570,739),(4580,740),(4628,746),(4643,750),(4656,754),(4686,756),(4714,760),(4740,766),(4772,770),(4800,775)]
theorem paidJ86K5 : PrimeHeightJob row job86 (job86.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K5 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K5.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K5
def capsJ87K0 : List (ℕ×ℕ) := [(4254,692),(4308,697),(4356,706),(4396,713),(4436,720),(4451,724),(4458,725),(4470,726),(4482,727),(4494,728),(4508,732),(4512,733),(4536,734),(4570,739),(4626,745),(4656,754),(4712,759),(4746,768)]
theorem paidJ87K0 : PrimeHeightJob row job87 (job87.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K0
def capsJ87K1 : List (ℕ×ℕ) := [(4026,658),(4036,660),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4678,756)]
theorem paidJ87K1 : PrimeHeightJob row job87 (job87.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K1
end ClosedCusp.HighWheel.CommonWheel237At24

namespace ClosedCusp.HighWheel.CommonWheel237At24
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(85,1),(85,2),(85,3),(85,4),(86,0),(86,1),(86,2),(86,3),(86,4),(86,5),(87,0),(87,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K1
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K2
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K3
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K4
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K0
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K1
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K2
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K3
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K4
  rcases hp with rfl | hp
  · have e : job86=b := Option.some.inj jb
    subst b
    change job86.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ86K5
  rcases hp with rfl | hp
  · have e : job87=b := Option.some.inj jb
    subst b
    change job87.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ87K0
  subst pair
  have e : job87=b := Option.some.inj jb
  subst b
  change job87.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ87K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At24

namespace ClosedCusp.HighWheel.CommonWheel237At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ87K2 : List (ℕ×ℕ) := [(3840,628),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720)]
theorem paidJ87K2 : PrimeHeightJob row job87 (job87.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K2
def capsJ87K3 : List (ℕ×ℕ) := [(3750,615),(3792,622),(3840,628),(3894,635),(3940,643),(3960,645),(3972,649),(3998,654),(4010,655),(4032,659),(4060,664),(4086,669),(4116,673),(4164,678),(4224,686)]
theorem paidJ87K3 : PrimeHeightJob row job87 (job87.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K3
def capsJ87K4 : List (ℕ×ℕ) := [(3656,601),(3680,606),(3710,610),(3750,615),(3792,622),(3827,627),(3840,628),(3862,630),(3894,635),(3908,637),(3924,641),(3962,646),(3995,652),(4026,658),(4052,663),(4074,667),(4104,670)]
theorem paidJ87K4 : PrimeHeightJob row job87 (job87.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K4
def capsJ88K0 : List (ℕ×ℕ) := [(3648,600),(3668,604),(3700,608),(3736,613),(3782,619),(3834,627),(3872,631),(3912,638),(3946,644),(3972,649),(3995,652),(4006,655)]
theorem paidJ88K0 : PrimeHeightJob row job88 (job88.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K0
def capsJ88K1 : List (ℕ×ℕ) := [(3456,573),(3458,574),(3500,576),(3526,583),(3552,587),(3576,591),(3618,595),(3630,597),(3656,601),(3660,602),(3668,604),(3684,607),(3704,609),(3736,613),(3766,617),(3780,618),(3812,625),(3820,626),(3878,632),(3932,642),(3974,651),(3998,654)]
theorem paidJ88K1 : PrimeHeightJob row job88 (job88.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K1 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K1
def capsJ88K2 : List (ℕ×ℕ) := [(3290,548),(3332,552),(3354,559),(3360,560),(3376,562),(3390,563),(3400,565),(3428,569),(3444,571),(3456,573),(3458,574),(3462,575),(3504,577),(3510,578),(3518,581),(3532,584),(3552,587),(3566,589),(3572,590),(3612,594),(3618,595),(3648,600),(3666,603),(3680,606),(3704,609),(3716,612),(3780,618),(3796,623)]
theorem paidJ88K2 : PrimeHeightJob row job88 (job88.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K2
def capsJ88K3 : List (ℕ×ℕ) := [(3210,535),(3236,539),(3276,544),(3320,550),(3348,558),(3354,559),(3360,560),(3372,561),(3376,562),(3394,564),(3416,567),(3438,570),(3458,574),(3504,577),(3542,585),(3576,591),(3612,594)]
theorem paidJ88K3 : PrimeHeightJob row job88 (job88.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K3 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K3.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K3
def capsJ88K4 : List (ℕ×ℕ) := [(3136,522),(3156,527),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3288,547),(3312,549),(3320,550),(3334,553),(3347,556),(3354,559),(3360,560),(3372,561),(3390,563),(3410,566),(3428,569),(3444,571),(3462,575),(3510,578),(3512,579)]
theorem paidJ88K4 : PrimeHeightJob row job88 (job88.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K4
def capsJ88K5 : List (ℕ×ℕ) := [(3108,516),(3140,523),(3158,528),(3180,531),(3210,535),(3222,538),(3236,539),(3246,541),(3260,542),(3278,545),(3290,548),(3320,550),(3342,555),(3354,559),(3372,561),(3394,564),(3416,567),(3422,568)]
theorem paidJ88K5 : PrimeHeightJob row job88 (job88.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K5 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K5.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K5
def capsJ89K0 : List (ℕ×ℕ) := [(2990,499),(3014,504),(3034,506),(3056,509),(3086,513),(3110,517),(3126,519),(3131,520),(3152,526),(3158,528),(3161,529),(3170,530),(3180,531),(3182,532),(3186,533),(3204,534),(3210,535),(3216,537),(3222,538),(3236,539),(3240,540),(3246,541),(3260,542),(3262,543),(3278,545),(3282,546),(3312,549),(3320,550),(3334,553),(3342,555),(3347,556),(3360,560),(3376,562),(3389,563)]
theorem paidJ89K0 : PrimeHeightJob row job89 (job89.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K0
def capsJ89K1 : List (ℕ×ℕ) := [(2820,474),(2838,477),(2870,480),(2906,485),(2946,491),(2960,494),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3258,542)]
theorem paidJ89K1 : PrimeHeightJob row job89 (job89.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K1 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K1.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K1
def capsJ89K2 : List (ℕ×ℕ) := [(2746,463),(2772,466),(2798,470),(2826,475),(2846,479),(2882,483),(2906,485),(2929,489),(2940,490),(2982,496),(3010,503),(3034,506),(3084,512)]
theorem paidJ89K2 : PrimeHeightJob row job89 (job89.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K2
end ClosedCusp.HighWheel.CommonWheel237At36

namespace ClosedCusp.HighWheel.CommonWheel237At36
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(87,2),(87,3),(87,4),(88,0),(88,1),(88,2),(88,3),(88,4),(88,5),(89,0),(89,1),(89,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job87=b := Option.some.inj jb
    subst b
    change job87.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ87K2
  rcases hp with rfl | hp
  · have e : job87=b := Option.some.inj jb
    subst b
    change job87.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ87K3
  rcases hp with rfl | hp
  · have e : job87=b := Option.some.inj jb
    subst b
    change job87.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ87K4
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K0
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K1
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K2
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K3
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K4
  rcases hp with rfl | hp
  · have e : job88=b := Option.some.inj jb
    subst b
    change job88.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ88K5
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K0
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K1
  subst pair
  have e : job89=b := Option.some.inj jb
  subst b
  change job89.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ89K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At36

namespace ClosedCusp.HighWheel.CommonWheel237At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ89K3 : List (ℕ×ℕ) := [(2680,453),(2694,456),(2716,459),(2740,462),(2774,467),(2808,472),(2826,475),(2840,478),(2870,480),(2874,481),(2910,486),(2952,493),(2994,500),(3014,504)]
theorem paidJ89K3 : PrimeHeightJob row job89 (job89.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K3 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K3.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K3
def capsJ89K4 : List (ℕ×ℕ) := [(2552,432),(2582,436),(2602,441),(2618,444),(2640,447),(2670,451),(2694,456),(2722,460),(2762,465),(2802,471),(2840,478),(2906,485),(2928,488)]
theorem paidJ89K4 : PrimeHeightJob row job89 (job89.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K4
def capsJ89K5 : List (ℕ×ℕ) := [(2436,410),(2462,416),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468)]
theorem paidJ89K5 : PrimeHeightJob row job89 (job89.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K5
def capsJ89K6 : List (ℕ×ℕ) := [(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447)]
theorem paidJ89K6 : PrimeHeightJob row job89 (job89.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K6 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K6.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K6
def capsJ89K7 : List (ℕ×ℕ) := [(2310,391),(2330,396),(2360,400),(2386,405),(2430,409),(2466,417),(2490,423),(2506,427),(2532,430),(2562,434),(2582,436)]
theorem paidJ89K7 : PrimeHeightJob row job89 (job89.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K7 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K7.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K7
def capsJ89K8 : List (ℕ×ℕ) := [(2220,380),(2252,384),(2296,390),(2326,395),(2342,398),(2360,400),(2390,406),(2404,407),(2440,411),(2483,420),(2506,427)]
theorem paidJ89K8 : PrimeHeightJob row job89 (job89.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K8 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K8.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K8
def capsJ90K0 : List (ℕ×ℕ) := [(2183,375),(2198,378),(2226,381),(2260,386),(2310,391),(2336,397),(2370,402),(2406,407)]
theorem paidJ90K0 : PrimeHeightJob row job90 (job90.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K0
def capsJ90K1 : List (ℕ×ℕ) := [(2064,358),(2072,359),(2076,360),(2086,361),(2102,363),(2126,366),(2154,370),(2168,372),(2186,375),(2198,378),(2220,380),(2252,384),(2260,386),(2273,387),(2288,389),(2326,395),(2370,402),(2380,404)]
theorem paidJ90K1 : PrimeHeightJob row job90 (job90.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K1
def capsJ92K4 : List (ℕ×ℕ) := [(1346,235),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257),(1490,260)]
theorem paidJ92K4 : PrimeHeightJob row job92 (job92.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K4
def capsJ93K0 : List (ℕ×ℕ) := [(1320,230),(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252)]
theorem paidJ93K0 : PrimeHeightJob row job93 (job93.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K0
def capsJ93K1 : List (ℕ×ℕ) := [(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1410,246),(1422,248)]
theorem paidJ93K1 : PrimeHeightJob row job93 (job93.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K1
def capsJ93K2 : List (ℕ×ℕ) := [(1248,219),(1266,222),(1284,225),(1304,228),(1332,232),(1362,237),(1377,242)]
theorem paidJ93K2 : PrimeHeightJob row job93 (job93.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K2
end ClosedCusp.HighWheel.CommonWheel237At48

namespace ClosedCusp.HighWheel.CommonWheel237At48
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(89,3),(89,4),(89,5),(89,6),(89,7),(89,8),(90,0),(90,1),(92,4),(93,0),(93,1),(93,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K3
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K4
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K5
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[6]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K6
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[7]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K7
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[8]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K8
  rcases hp with rfl | hp
  · have e : job90=b := Option.some.inj jb
    subst b
    change job90.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ90K0
  rcases hp with rfl | hp
  · have e : job90=b := Option.some.inj jb
    subst b
    change job90.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ90K1
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K4
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K0
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K1
  subst pair
  have e : job93=b := Option.some.inj jb
  subst b
  change job93.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ93K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At48

namespace ClosedCusp.HighWheel.CommonWheel237At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ93K3 : List (ℕ×ℕ) := [(1190,209),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1344,234)]
theorem paidJ93K3 : PrimeHeightJob row job93 (job93.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K3
def capsJ93K4 : List (ℕ×ℕ) := [(1130,200),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1277,224)]
theorem paidJ93K4 : PrimeHeightJob row job93 (job93.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K4
def capsJ94K0 : List (ℕ×ℕ) := [(1122,198),(1130,200),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1218,214)]
theorem paidJ94K0 : PrimeHeightJob row job94 (job94.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K0
def capsJ94K1 : List (ℕ×ℕ) := [(1092,193),(1106,195),(1116,197),(1124,199),(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1212,213)]
theorem paidJ94K1 : PrimeHeightJob row job94 (job94.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K1
def capsJ94K2 : List (ℕ×ℕ) := [(1068,189),(1080,191),(1092,193),(1106,195),(1122,198),(1134,201),(1148,203),(1164,205),(1178,207)]
theorem paidJ94K2 : PrimeHeightJob row job94 (job94.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K2
def capsJ94K3 : List (ℕ×ℕ) := [(1016,181),(1022,183),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1148,203)]
theorem paidJ94K3 : PrimeHeightJob row job94 (job94.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K3
def capsJ94K4 : List (ℕ×ℕ) := [(966,172),(976,174),(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193)]
theorem paidJ94K4 : PrimeHeightJob row job94 (job94.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K4
def capsJ94K5 : List (ℕ×ℕ) := [(960,171),(968,173),(980,175),(994,177),(1008,179),(1020,182),(1026,184),(1036,185)]
theorem paidJ94K5 : PrimeHeightJob row job94 (job94.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K5
def capsJ95K0 : List (ℕ×ℕ) := [(942,169),(960,171),(980,175),(998,178),(1020,182),(1034,185)]
theorem paidJ95K0 : PrimeHeightJob row job95 (job95.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K0
def capsJ95K1 : List (ℕ×ℕ) := [(912,165),(930,166),(952,170),(976,174),(998,178),(1008,179)]
theorem paidJ95K1 : PrimeHeightJob row job95 (job95.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K1
def capsJ95K2 : List (ℕ×ℕ) := [(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(982,176)]
theorem paidJ95K2 : PrimeHeightJob row job95 (job95.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K2
def capsJ95K3 : List (ℕ×ℕ) := [(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(930,166),(936,168)]
theorem paidJ95K3 : PrimeHeightJob row job95 (job95.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K3
end ClosedCusp.HighWheel.CommonWheel237At60

namespace ClosedCusp.HighWheel.CommonWheel237At60
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(93,3),(93,4),(94,0),(94,1),(94,2),(94,3),(94,4),(94,5),(95,0),(95,1),(95,2),(95,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K3
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K4
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K0
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K1
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K2
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K3
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K4
  rcases hp with rfl | hp
  · have e : job94=b := Option.some.inj jb
    subst b
    change job94.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ94K5
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K0
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K1
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K2
  subst pair
  have e : job95=b := Option.some.inj jb
  subst b
  change job95.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ95K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At60

namespace ClosedCusp.HighWheel.CommonWheel237At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ95K4 : List (ℕ×ℕ) := [(810,147),(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160)]
theorem paidJ95K4 : PrimeHeightJob row job95 (job95.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K4
def capsJ96K0 : List (ℕ×ℕ) := [(810,147),(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(871,158)]
theorem paidJ96K0 : PrimeHeightJob row job96 (job96.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K0
def capsJ96K1 : List (ℕ×ℕ) := [(788,143),(800,145),(810,147),(816,149),(818,150),(828,151),(842,153),(852,155),(863,157)]
theorem paidJ96K1 : PrimeHeightJob row job96 (job96.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K1
def capsJ96K2 : List (ℕ×ℕ) := [(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153)]
theorem paidJ96K2 : PrimeHeightJob row job96 (job96.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K2
def capsJ96K3 : List (ℕ×ℕ) := [(708,130),(714,131),(720,132),(726,133),(732,134),(738,135),(744,136),(756,138),(768,140),(776,142),(792,144),(800,145)]
theorem paidJ96K3 : PrimeHeightJob row job96 (job96.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K3
def capsJ96K4 : List (ℕ×ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(758,139)]
theorem paidJ96K4 : PrimeHeightJob row job96 (job96.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K4
def capsJ96K5 : List (ℕ×ℕ) := [(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135)]
theorem paidJ96K5 : PrimeHeightJob row job96 (job96.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K5
def capsJ97K0 : List (ℕ×ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(732,134)]
theorem paidJ97K0 : PrimeHeightJob row job97 (job97.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K0
def capsJ97K1 : List (ℕ×ℕ) := [(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(720,132)]
theorem paidJ97K1 : PrimeHeightJob row job97 (job97.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K1
def capsJ97K2 : List (ℕ×ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(684,127)]
theorem paidJ97K2 : PrimeHeightJob row job97 (job97.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K2
def capsJ97K3 : List (ℕ×ℕ) := [(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(648,119)]
theorem paidJ97K3 : PrimeHeightJob row job97 (job97.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K3
def capsJ97K4 : List (ℕ×ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(634,117)]
theorem paidJ97K4 : PrimeHeightJob row job97 (job97.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K4
end ClosedCusp.HighWheel.CommonWheel237At72

namespace ClosedCusp.HighWheel.CommonWheel237At72
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(95,4),(96,0),(96,1),(96,2),(96,3),(96,4),(96,5),(97,0),(97,1),(97,2),(97,3),(97,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K4
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K0
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K1
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K2
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K3
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K4
  rcases hp with rfl | hp
  · have e : job96=b := Option.some.inj jb
    subst b
    change job96.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ96K5
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K0
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K1
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K2
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K3
  subst pair
  have e : job97=b := Option.some.inj jb
  subst b
  change job97.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ97K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At72

namespace ClosedCusp.HighWheel.CommonWheel237At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ98K0 : List (ℕ×ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115)]
theorem paidJ98K0 : PrimeHeightJob row job98 (job98.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K0
def capsJ98K1 : List (ℕ×ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(616,115)]
theorem paidJ98K1 : PrimeHeightJob row job98 (job98.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K1
def capsJ98K2 : List (ℕ×ℕ) := [(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(585,109)]
theorem paidJ98K2 : PrimeHeightJob row job98 (job98.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K2
def capsJ98K3 : List (ℕ×ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105)]
theorem paidJ98K3 : PrimeHeightJob row job98 (job98.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K3
def capsJ98K4 : List (ℕ×ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(540,101)]
theorem paidJ98K4 : PrimeHeightJob row job98 (job98.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K4
def capsJ98K5 : List (ℕ×ℕ) := [(492,93),(504,94),(510,96),(516,97),(524,99),(534,100)]
theorem paidJ98K5 : PrimeHeightJob row job98 (job98.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K5
def capsJ99K0 : List (ℕ×ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(521,99)]
theorem paidJ99K0 : PrimeHeightJob row job99 (job99.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K0
def capsJ99K1 : List (ℕ×ℕ) := [(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(503,94)]
theorem paidJ99K1 : PrimeHeightJob row job99 (job99.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K1
def capsJ99K2 : List (ℕ×ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(476,90)]
theorem paidJ99K2 : PrimeHeightJob row job99 (job99.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K2
def capsJ99K3 : List (ℕ×ℕ) := [(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88)]
theorem paidJ99K3 : PrimeHeightJob row job99 (job99.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K3
def capsJ99K4 : List (ℕ×ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87)]
theorem paidJ99K4 : PrimeHeightJob row job99 (job99.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K4
def capsJ100K0 : List (ℕ×ℕ) := [(410,78),(422,80),(432,82),(440,84)]
theorem paidJ100K0 : PrimeHeightJob row job100 (job100.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K0
end ClosedCusp.HighWheel.CommonWheel237At84

namespace ClosedCusp.HighWheel.CommonWheel237At84
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(98,0),(98,1),(98,2),(98,3),(98,4),(98,5),(99,0),(99,1),(99,2),(99,3),(99,4),(100,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K0
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K1
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K2
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K3
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K4
  rcases hp with rfl | hp
  · have e : job98=b := Option.some.inj jb
    subst b
    change job98.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ98K5
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K0
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K1
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K2
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K3
  rcases hp with rfl | hp
  · have e : job99=b := Option.some.inj jb
    subst b
    change job99.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ99K4
  subst pair
  have e : job100=b := Option.some.inj jb
  subst b
  change job100.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ100K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At84

namespace ClosedCusp.HighWheel.CommonWheel237At96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ100K1 : List (ℕ×ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82)]
theorem paidJ100K1 : PrimeHeightJob row job100 (job100.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K1
def capsJ100K2 : List (ℕ×ℕ) := [(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ100K2 : PrimeHeightJob row job100 (job100.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K2
def capsJ100K3 : List (ℕ×ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76)]
theorem paidJ100K3 : PrimeHeightJob row job100 (job100.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K3
def capsJ100K4 : List (ℕ×ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74)]
theorem paidJ100K4 : PrimeHeightJob row job100 (job100.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K4
def capsJ101K0 : List (ℕ×ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71)]
theorem paidJ101K0 : PrimeHeightJob row job101 (job101.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K0
def capsJ101K1 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(366,70)]
theorem paidJ101K1 : PrimeHeightJob row job101 (job101.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K1
def capsJ101K2 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(349,67)]
theorem paidJ101K2 : PrimeHeightJob row job101 (job101.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K2
def capsJ101K3 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(341,66)]
theorem paidJ101K3 : PrimeHeightJob row job101 (job101.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K3
def capsJ101K4 : List (ℕ×ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(330,64)]
theorem paidJ101K4 : PrimeHeightJob row job101 (job101.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K4
def capsJ101K5 : List (ℕ×ℕ) := [(296,58),(300,59),(304,60),(310,61),(315,62)]
theorem paidJ101K5 : PrimeHeightJob row job101 (job101.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K5
def capsJ102K0 : List (ℕ×ℕ) := [(278,56),(288,57),(300,59),(310,61),(315,62)]
theorem paidJ102K0 : PrimeHeightJob row job102 (job102.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K0
def capsJ102K1 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(297,59)]
theorem paidJ102K1 : PrimeHeightJob row job102 (job102.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K1
end ClosedCusp.HighWheel.CommonWheel237At96

namespace ClosedCusp.HighWheel.CommonWheel237At96
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(100,1),(100,2),(100,3),(100,4),(101,0),(101,1),(101,2),(101,3),(101,4),(101,5),(102,0),(102,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K1
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K2
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K3
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K4
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K0
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K1
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K2
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K3
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K4
  rcases hp with rfl | hp
  · have e : job101=b := Option.some.inj jb
    subst b
    change job101.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ101K5
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K0
  subst pair
  have e : job102=b := Option.some.inj jb
  subst b
  change job102.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ102K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At96

namespace ClosedCusp.HighWheel.CommonWheel237At108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ102K2 : List (ℕ×ℕ) := [(270,54),(272,55),(278,56),(288,57),(290,58)]
theorem paidJ102K2 : PrimeHeightJob row job102 (job102.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K2
def capsJ102K3 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(285,57)]
theorem paidJ102K3 : PrimeHeightJob row job102 (job102.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K3
def capsJ102K4 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(268,54)]
theorem paidJ102K4 : PrimeHeightJob row job102 (job102.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K4
def capsJ103K0 : List (ℕ×ℕ) := [(242,49),(246,50),(252,51),(260,52),(265,53)]
theorem paidJ103K0 : PrimeHeightJob row job103 (job103.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K0
def capsJ103K1 : List (ℕ×ℕ) := [(240,48),(242,49),(246,50),(252,51),(256,52)]
theorem paidJ103K1 : PrimeHeightJob row job103 (job103.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K1
def capsJ103K2 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51)]
theorem paidJ103K2 : PrimeHeightJob row job103 (job103.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K2
def capsJ103K3 : List (ℕ×ℕ) := [(218,46),(230,47),(242,49)]
theorem paidJ103K3 : PrimeHeightJob row job103 (job103.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K3
def capsJ103K4 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47)]
theorem paidJ103K4 : PrimeHeightJob row job103 (job103.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K4
def capsJ104K0 : List (ℕ×ℕ) := [(212,44),(216,45),(218,46),(224,47)]
theorem paidJ104K0 : PrimeHeightJob row job104 (job104.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K0
def capsJ104K1 : List (ℕ×ℕ) := [(200,42),(210,43),(216,45),(218,46)]
theorem paidJ104K1 : PrimeHeightJob row job104 (job104.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K1
def capsJ104K2 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43),(212,44)]
theorem paidJ104K2 : PrimeHeightJob row job104 (job104.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K2
def capsJ104K3 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(207,43)]
theorem paidJ104K3 : PrimeHeightJob row job104 (job104.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K3
end ClosedCusp.HighWheel.CommonWheel237At108

namespace ClosedCusp.HighWheel.CommonWheel237At108
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(102,2),(102,3),(102,4),(103,0),(103,1),(103,2),(103,3),(103,4),(104,0),(104,1),(104,2),(104,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K2
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K3
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K4
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K0
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K1
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K2
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K3
  rcases hp with rfl | hp
  · have e : job103=b := Option.some.inj jb
    subst b
    change job103.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ103K4
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K0
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K1
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K2
  subst pair
  have e : job104=b := Option.some.inj jb
  subst b
  change job104.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ104K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At108

namespace ClosedCusp.HighWheel.CommonWheel237At120
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ104K4 : List (ℕ×ℕ) := [(182,38),(186,39),(188,40),(196,41)]
theorem paidJ104K4 : PrimeHeightJob row job104 (job104.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K4
def capsJ105K0 : List (ℕ×ℕ) := [(182,38),(186,39),(188,40)]
theorem paidJ105K0 : PrimeHeightJob row job105 (job105.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K0
def capsJ105K1 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39)]
theorem paidJ105K1 : PrimeHeightJob row job105 (job105.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K1
def capsJ105K2 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38)]
theorem paidJ105K2 : PrimeHeightJob row job105 (job105.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K2
def capsJ105K3 : List (ℕ×ℕ) := [(162,35),(168,36),(176,37),(179,38)]
theorem paidJ105K3 : PrimeHeightJob row job105 (job105.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K3
def capsJ105K4 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36)]
theorem paidJ105K4 : PrimeHeightJob row job105 (job105.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K4
def capsJ105K5 : List (ℕ×ℕ) := [(156,33),(158,34),(161,35)]
theorem paidJ105K5 : PrimeHeightJob row job105 (job105.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K5
def capsJ106K0 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(161,35)]
theorem paidJ106K0 : PrimeHeightJob row job106 (job106.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K0
def capsJ106K1 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33)]
theorem paidJ106K1 : PrimeHeightJob row job106 (job106.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K1
def capsJ106K2 : List (ℕ×ℕ) := [(140,30),(146,31),(152,32)]
theorem paidJ106K2 : PrimeHeightJob row job106 (job106.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K2
def capsJ106K3 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(145,31)]
theorem paidJ106K3 : PrimeHeightJob row job106 (job106.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K3
def capsJ106K4 : List (ℕ×ℕ) := [(130,28),(136,29),(138,30)]
theorem paidJ106K4 : PrimeHeightJob row job106 (job106.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K4
end ClosedCusp.HighWheel.CommonWheel237At120

namespace ClosedCusp.HighWheel.CommonWheel237At120
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(104,4),(105,0),(105,1),(105,2),(105,3),(105,4),(105,5),(106,0),(106,1),(106,2),(106,3),(106,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K4
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K0
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K1
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K2
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K3
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K4
  rcases hp with rfl | hp
  · have e : job105=b := Option.some.inj jb
    subst b
    change job105.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ105K5
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K0
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K1
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K2
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K3
  subst pair
  have e : job106=b := Option.some.inj jb
  subst b
  change job106.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ106K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At120

namespace ClosedCusp.HighWheel.CommonWheel237At132
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ107K0 : List (ℕ×ℕ) := [(126,27),(130,28),(134,29)]
theorem paidJ107K0 : PrimeHeightJob row job107 (job107.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K0
def capsJ107K1 : List (ℕ×ℕ) := [(126,27),(130,28),(134,29)]
theorem paidJ107K1 : PrimeHeightJob row job107 (job107.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K1
def capsJ107K2 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28)]
theorem paidJ107K2 : PrimeHeightJob row job107 (job107.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K2
def capsJ107K3 : List (ℕ×ℕ) := [(114,25),(120,26),(123,27)]
theorem paidJ107K3 : PrimeHeightJob row job107 (job107.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K3
def capsJ107K4 : List (ℕ×ℕ) := [(110,24),(114,25),(117,26)]
theorem paidJ107K4 : PrimeHeightJob row job107 (job107.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K4
def capsJ107K5 : List (ℕ×ℕ) := [(110,24),(114,25)]
theorem paidJ107K5 : PrimeHeightJob row job107 (job107.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K5
def capsJ108K0 : List (ℕ×ℕ) := [(110,24),(114,25)]
theorem paidJ108K0 : PrimeHeightJob row job108 (job108.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K0
def capsJ108K1 : List (ℕ×ℕ) := [(100,23),(110,24),(112,25)]
theorem paidJ108K1 : PrimeHeightJob row job108 (job108.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K1
def capsJ108K2 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ108K2 : PrimeHeightJob row job108 (job108.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K2
def capsJ108K3 : List (ℕ×ℕ) := [(94,22),(100,23)]
theorem paidJ108K3 : PrimeHeightJob row job108 (job108.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K3
def capsJ108K4 : List (ℕ×ℕ) := [(94,22),(100,23)]
theorem paidJ108K4 : PrimeHeightJob row job108 (job108.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K4
def capsJ109K0 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ109K0 : PrimeHeightJob row job109 (job109.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K0
end ClosedCusp.HighWheel.CommonWheel237At132

namespace ClosedCusp.HighWheel.CommonWheel237At132
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(107,0),(107,1),(107,2),(107,3),(107,4),(107,5),(108,0),(108,1),(108,2),(108,3),(108,4),(109,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K0
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K1
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K2
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K3
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K4
  rcases hp with rfl | hp
  · have e : job107=b := Option.some.inj jb
    subst b
    change job107.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ107K5
  rcases hp with rfl | hp
  · have e : job108=b := Option.some.inj jb
    subst b
    change job108.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ108K0
  rcases hp with rfl | hp
  · have e : job108=b := Option.some.inj jb
    subst b
    change job108.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ108K1
  rcases hp with rfl | hp
  · have e : job108=b := Option.some.inj jb
    subst b
    change job108.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ108K2
  rcases hp with rfl | hp
  · have e : job108=b := Option.some.inj jb
    subst b
    change job108.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ108K3
  rcases hp with rfl | hp
  · have e : job108=b := Option.some.inj jb
    subst b
    change job108.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ108K4
  subst pair
  have e : job109=b := Option.some.inj jb
  subst b
  change job109.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ109K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At132

namespace ClosedCusp.HighWheel.CommonWheel237At144
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row237
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ109K1 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ109K1 : PrimeHeightJob row job109 (job109.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K1
def capsJ120K2 : List (ℕ×ℕ) := [(14,5)]
theorem paidJ120K2 : PrimeHeightJob row job120 (job120.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ120K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K2
def capsJ121K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K1 : PrimeHeightJob row job121 (job121.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K1
def capsJ121K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ121K3 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K3 : PrimeHeightJob row job121 (job121.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K3
def capsJ121K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K4 : PrimeHeightJob row job121 (job121.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K4
def capsJ122K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K0 : PrimeHeightJob row job122 (job122.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K0
def capsJ122K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K1 : PrimeHeightJob row job122 (job122.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K1
def capsJ123K4 : List (ℕ×ℕ) := [(8,3)]
theorem paidJ123K4 : PrimeHeightJob row job123 (job123.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K4
def capsJ124K0 : List (ℕ×ℕ) := [(8,3)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 240 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
end ClosedCusp.HighWheel.CommonWheel237At144

namespace ClosedCusp.HighWheel.CommonWheel237At144
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(109,1),(120,2),(121,1),(121,2),(121,3),(121,4),(122,0),(122,1),(123,4),(124,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K1
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K2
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
    change job121.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K3
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K4
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K0
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K1
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K4
  subst pair
  have e : job124=b := Option.some.inj jb
  subst b
  change job124.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ124K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel237At144

namespace ClosedCusp.CommonWheel237All
open LegendreP2.Skeleton ActualS8Row237
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel237At0.indices, HighWheel.CommonWheel237At12.indices, HighWheel.CommonWheel237At24.indices, HighWheel.CommonWheel237At36.indices, HighWheel.CommonWheel237At48.indices, HighWheel.CommonWheel237At60.indices, HighWheel.CommonWheel237At72.indices, HighWheel.CommonWheel237At84.indices, HighWheel.CommonWheel237At96.indices, HighWheel.CommonWheel237At108.indices, HighWheel.CommonWheel237At120.indices, HighWheel.CommonWheel237At132.indices, HighWheel.CommonWheel237At144.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At72.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At84.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At96.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At108.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At120.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel237At132.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel237At144.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel237All
