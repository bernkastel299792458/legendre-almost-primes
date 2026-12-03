import RowWheel
import S8.RealRows.ActualS8Row244
import Caps73u4
import CapsGroup113
import CapsGroup127
import S8.RealRows.Remainder
import CapsGroup97
import Caps67u1
import CapsGroup109
import Caps73u1
namespace ClosedCusp.HighWheel.CommonWheel244At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ79K13 : List (ℕ×ℕ) := [(21260,3057),(21396,3078),(21520,3098),(21696,3116),(21864,3139),(21984,3156),(22056,3166),(22092,3171),(22208,3184),(22332,3202),(22432,3214),(22480,3222),(22548,3235),(22604,3243),(22684,3250),(22760,3262),(22840,3273),(22860,3274),(22900,3279),(22972,3289),(22976,3290),(23132,3306),(23148,3308),(23232,3319),(23280,3329),(23392,3340),(23492,3351),(23536,3357),(23644,3374),(23696,3377),(23848,3400),(23964,3412),(24060,3427),(24120,3433),(24304,3457),(24368,3466),(24528,3486),(24772,3519),(24996,3550),(25068,3560)]
theorem paidJ79K13 : PrimeHeightJob row job79 (job79.block.steps[13]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K13 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K13.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K13
def capsJ79K14 : List (ℕ×ℕ) := [(20092,2906),(20160,2915),(20208,2923),(20272,2932),(20316,2940),(20372,2947),(20424,2955),(20500,2962),(20584,2974),(20700,2986),(20812,3001),(20944,3019),(21072,3035),(21260,3057),(21292,3062),(21328,3067),(21376,3074),(21432,3082),(21440,3083),(21480,3089),(21492,3093),(21536,3099),(21560,3102),(21608,3107),(21640,3110),(21696,3116),(21780,3128),(21864,3139),(21924,3148),(22004,3161),(22092,3171),(22208,3184),(22332,3202),(22404,3210),(22472,3220),(22592,3240),(22716,3255),(22860,3274),(23016,3294),(23232,3319),(23480,3349),(23696,3377),(23820,3395)]
theorem paidJ79K14 : PrimeHeightJob row job79 (job79.block.steps[14]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K14 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K14.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K14
def capsJ79K15 : List (ℕ×ℕ) := [(19584,2840),(19664,2850),(19748,2862),(19868,2874),(19956,2891),(20076,2901),(20160,2915),(20204,2922),(20208,2923),(20280,2933),(20316,2940),(20376,2948),(20448,2957),(20544,2967),(20584,2974),(20628,2980),(20744,2990),(20764,2993),(20812,3001),(20856,3008),(20916,3013),(20932,3017),(21032,3028),(21072,3035),(21136,3043),(21260,3057),(21360,3071),(21376,3074),(21408,3080),(21460,3086),(21492,3093),(21536,3099),(21560,3102),(21608,3107),(21640,3110),(21724,3120),(21768,3126),(21816,3133),(21908,3145),(21992,3158),(22092,3171),(22208,3184),(22332,3202),(22476,3221),(22520,3229)]
theorem paidJ79K15 : PrimeHeightJob row job79 (job79.block.steps[15]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K15 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K15.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K15
def capsJ79K16 : List (ℕ×ℕ) := [(19128,2772),(19228,2788),(19356,2806),(19428,2817),(19504,2831),(19632,2846),(19700,2855),(19800,2865),(19884,2877),(19940,2888),(20016,2893),(20092,2906),(20124,2910),(20188,2920),(20228,2926),(20280,2933),(20316,2940),(20372,2947),(20416,2953),(20472,2958),(20540,2966),(20616,2978),(20680,2985),(20768,2994),(20796,2996),(20844,3007),(20920,3014),(20992,3023),(21064,3032),(21116,3040),(21228,3054),(21304,3065),(21344,3070),(21464,3087),(21564,3103),(21636,3108),(21780,3128),(21916,3147),(21936,3151)]
theorem paidJ79K16 : PrimeHeightJob row job79 (job79.block.steps[16]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K16 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K16.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K16
def capsJ79K17 : List (ℕ×ℕ) := [(18296,2663),(18444,2680),(18564,2697),(18572,2699),(18660,2713),(18736,2720),(18808,2729),(18828,2733),(18892,2745),(18924,2750),(18928,2751),(19008,2763),(19060,2768),(19068,2769),(19168,2776),(19184,2778),(19228,2788),(19264,2792),(19284,2797),(19308,2799),(19348,2804),(19404,2811),(19428,2817),(19452,2820),(19488,2829),(19564,2837),(19596,2841),(19644,2848),(19708,2856),(19712,2857),(19740,2859),(19748,2862),(19800,2865),(19856,2873),(19868,2874),(19884,2877),(19932,2886),(19956,2891),(20020,2893),(20040,2896),(20076,2901),(20092,2906),(20140,2913),(20160,2915),(20172,2917),(20204,2922),(20208,2923),(20244,2927),(20280,2933),(20312,2939),(20356,2944),(20376,2948),(20416,2953),(20424,2955),(20448,2957),(20480,2959),(20500,2962),(20508,2964),(20548,2968),(20612,2977),(20616,2978),(20628,2980),(20700,2986),(20744,2990),(20808,3000),(20856,3008),(20924,3015),(21004,3026),(21064,3032),(21196,3050),(21360,3071)]
theorem paidJ79K17 : PrimeHeightJob row job79 (job79.block.steps[17]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K17 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K17.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K17
def capsJ80K0 : List (ℕ×ℕ) := [(18132,2639),(18240,2655),(18340,2669),(18496,2686),(18640,2709),(18732,2719),(18736,2720),(18844,2735),(18928,2751),(19008,2763),(19160,2774),(19184,2778),(19260,2791),(19264,2792),(19348,2804),(19424,2816),(19472,2826),(19528,2833),(19596,2841),(19664,2850),(19688,2853),(19712,2857),(19740,2859),(19748,2862),(19800,2865),(19824,2869),(19856,2873),(19900,2881),(19940,2888),(20024,2894),(20092,2906),(20160,2915),(20208,2923),(20272,2932),(20316,2940),(20376,2948),(20416,2953)]
theorem paidJ80K0 : PrimeHeightJob row job80 (job80.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K0
def capsJ80K1 : List (ℕ×ℕ) := [(17164,2511),(17240,2520),(17320,2533),(17404,2543),(17500,2556),(17620,2571),(17652,2577),(17700,2584),(17716,2588),(17736,2591),(17776,2597),(17836,2603),(17912,2612),(17984,2620),(18000,2622),(18108,2636),(18156,2642),(18160,2644),(18216,2652),(18276,2660),(18316,2665),(18336,2668),(18428,2677),(18484,2685),(18504,2688),(18556,2697),(18572,2699),(18632,2707),(18652,2712),(18660,2713),(18688,2716),(18736,2720),(18752,2722),(18800,2727),(18808,2729),(18856,2737),(18892,2745),(18924,2750),(18932,2752),(18956,2755),(18984,2759),(19008,2763),(19056,2767),(19108,2770),(19160,2774),(19228,2788),(19296,2798),(19308,2799),(19404,2811),(19428,2817),(19468,2825),(19528,2833),(19564,2837),(19620,2843),(19664,2850),(19708,2856),(19824,2869),(19932,2886),(20076,2901),(20204,2922),(20244,2927)]
theorem paidJ80K1 : PrimeHeightJob row job80 (job80.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K1
def capsJ80K2 : List (ℕ×ℕ) := [(16708,2453),(16784,2461),(16868,2472),(16952,2485),(17012,2493),(17080,2502),(17148,2510),(17208,2515),(17240,2520),(17288,2527),(17332,2534),(17368,2538),(17444,2549),(17500,2556),(17532,2562),(17576,2565),(17620,2571),(17640,2573),(17648,2576),(17700,2584),(17712,2587),(17736,2591),(17776,2597),(17836,2603),(17848,2605),(17860,2606),(17864,2606),(17912,2612),(17928,2615),(17972,2619),(18000,2622),(18032,2628),(18108,2636),(18160,2644),(18188,2649),(18216,2652),(18240,2655),(18280,2661),(18328,2666),(18340,2669),(18380,2673),(18424,2676),(18440,2679),(18452,2682),(18504,2688),(18544,2695),(18552,2697),(18588,2701),(18612,2704),(18636,2708),(18660,2713),(18736,2720),(18760,2724),(18808,2729),(18856,2737),(18864,2741),(18924,2750),(18972,2758),(18996,2762),(19068,2769),(19184,2778)]
theorem paidJ80K2 : PrimeHeightJob row job80 (job80.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K2
def capsJ80K3 : List (ℕ×ℕ) := [(16252,2391),(16308,2397),(16392,2407),(16476,2420),(16576,2432),(16668,2447),(16756,2456),(16784,2461),(16828,2466),(16892,2477),(16952,2485),(17012,2493),(17080,2502),(17148,2510),(17196,2514),(17236,2519),(17296,2528),(17316,2531),(17368,2538),(17436,2547),(17500,2556),(17576,2565),(17588,2568),(17632,2572),(17648,2576),(17700,2584),(17712,2587),(17736,2591),(17764,2594),(17776,2597),(17800,2599),(17836,2603),(17900,2609),(17912,2612),(17964,2617),(18032,2628),(18112,2637),(18156,2642),(18188,2649),(18280,2661),(18380,2673),(18504,2688),(18632,2707),(18688,2716)]
theorem paidJ80K3 : PrimeHeightJob row job80 (job80.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K3
def capsJ80K4 : List (ℕ×ℕ) := [(15456,2281),(15532,2291),(15608,2303),(15680,2310),(15708,2314),(15740,2320),(15796,2329),(15800,2330),(15876,2339),(15884,2341),(15924,2347),(15932,2349),(15972,2353),(15988,2355),(16028,2358),(16036,2360),(16060,2366),(16104,2370),(16132,2372),(16172,2377),(16176,2378),(16216,2386),(16228,2388),(16252,2391),(16260,2392),(16304,2396),(16328,2400),(16348,2401),(16356,2403),(16388,2406),(16396,2408),(16440,2414),(16448,2417),(16456,2418),(16472,2419),(16496,2421),(16500,2422),(16552,2430),(16560,2431),(16564,2432),(16600,2436),(16620,2440),(16632,2442),(16668,2447),(16672,2448),(16676,2449),(16688,2451),(16708,2453),(16752,2455),(16764,2457),(16772,2459),(16784,2461),(16808,2463),(16828,2466),(16840,2468),(16860,2470),(16872,2473),(16888,2476),(16900,2478),(16912,2480),(16928,2483),(16952,2485),(16968,2487),(16980,2490),(16984,2491),(17008,2492),(17020,2495),(17040,2496),(17044,2498),(17072,2500),(17092,2504),(17104,2506),(17128,2507),(17136,2508),(17164,2511),(17192,2513),(17228,2517),(17240,2520),(17304,2529),(17316,2531),(17364,2537),(17368,2538),(17404,2543),(17436,2547),(17496,2555),(17500,2556),(17516,2558),(17600,2570),(17620,2571),(17640,2573),(17668,2579),(17684,2581),(17720,2589),(17764,2594),(17836,2603),(17848,2605),(17928,2615),(17964,2617),(18100,2634),(18188,2649)]
theorem paidJ80K4 : PrimeHeightJob row job80 (job80.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K4
def capsJ80K5 : List (ℕ×ℕ) := [(15360,2270),(15444,2279),(15552,2293),(15580,2299),(15608,2303),(15676,2309),(15772,2324),(15796,2329),(15836,2334),(15868,2338),(15932,2349),(16028,2358),(16052,2364),(16060,2366),(16132,2372),(16204,2384),(16228,2388),(16260,2392),(16304,2396),(16388,2406),(16456,2418),(16472,2419),(16524,2426),(16564,2432),(16620,2440),(16676,2449),(16684,2450),(16732,2454),(16752,2455),(16784,2461),(16840,2468),(16888,2476),(16912,2480),(16944,2484),(16968,2487),(17008,2492),(17044,2498),(17084,2503),(17140,2509),(17228,2517),(17236,2519)]
theorem paidJ80K5 : PrimeHeightJob row job80 (job80.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K5 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K5.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K5
def capsJ81K0 : List (ℕ×ℕ) := [(14656,2173),(14724,2183),(14796,2193),(14868,2204),(14936,2215),(15008,2225),(15040,2229),(15060,2232),(15092,2236),(15096,2237),(15120,2240),(15168,2244),(15204,2248),(15216,2251),(15280,2260),(15328,2265),(15340,2268),(15428,2278),(15460,2283),(15464,2284),(15520,2289),(15576,2297),(15588,2301),(15628,2305),(15632,2306),(15696,2313),(15756,2321),(15772,2324),(15824,2332),(15876,2339),(15884,2341),(15896,2344),(15920,2346),(15936,2350),(15948,2352),(15984,2354),(16028,2358),(16040,2361),(16060,2366),(16104,2370),(16148,2375),(16184,2380),(16200,2382),(16252,2391),(16320,2399),(16380,2405),(16408,2409),(16500,2422),(16516,2425),(16600,2436),(16652,2445),(16684,2450),(16772,2459),(16888,2476),(16976,2489),(17104,2506),(17136,2508)]
theorem paidJ81K0 : PrimeHeightJob row job81 (job81.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K0
end ClosedCusp.HighWheel.CommonWheel244At0

namespace ClosedCusp.HighWheel.CommonWheel244At0
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(79,13),(79,14),(79,15),(79,16),(79,17),(80,0),(80,1),(80,2),(80,3),(80,4),(80,5),(81,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job79=b := Option.some.inj jb
    subst b
    change job79.block.steps[16]?=some s at st
    simpa only [st,Option.getD_some] using paidJ79K16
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
  subst pair
  have e : job81=b := Option.some.inj jb
  subst b
  change job81.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ81K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At0

namespace ClosedCusp.HighWheel.CommonWheel244At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ81K1 : List (ℕ×ℕ) := [(14312,2123),(14420,2139),(14476,2150),(14508,2154),(14544,2160),(14596,2168),(14604,2169),(14676,2175),(14700,2179),(14704,2181),(14736,2185),(14796,2193),(14868,2204),(14872,2205),(14916,2211),(14936,2215),(14980,2219),(15008,2225),(15028,2228),(15060,2232),(15092,2236),(15096,2237),(15120,2240),(15192,2246),(15204,2248),(15264,2256),(15280,2260),(15292,2261),(15332,2266),(15336,2267),(15400,2274),(15428,2278),(15448,2280),(15464,2284),(15520,2289),(15552,2293),(15576,2297),(15628,2305),(15632,2306),(15668,2308),(15712,2315),(15724,2318),(15772,2324),(15824,2332),(15876,2339),(15884,2341),(15920,2346),(15948,2352),(15984,2354),(16040,2361),(16048,2363),(16104,2370),(16132,2372),(16200,2382),(16300,2395),(16340,2401)]
theorem paidJ81K1 : PrimeHeightJob row job81 (job81.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K1
def capsJ81K2 : List (ℕ×ℕ) := [(13948,2073),(14044,2089),(14116,2099),(14168,2103),(14220,2111),(14308,2122),(14324,2125),(14336,2127),(14420,2139),(14440,2143),(14488,2152),(14496,2153),(14540,2159),(14544,2160),(14580,2165),(14596,2168),(14628,2171),(14672,2174),(14684,2177),(14700,2179),(14748,2187),(14772,2188),(14796,2193),(14836,2197),(14848,2199),(14880,2206),(14908,2210),(14916,2211),(14928,2214),(14944,2217),(14948,2218),(14992,2221),(15008,2225),(15012,2226),(15028,2228),(15040,2229),(15060,2232),(15068,2235),(15092,2236),(15108,2238),(15152,2242),(15192,2246),(15204,2248),(15252,2255),(15264,2256),(15272,2258),(15280,2260),(15316,2263),(15360,2270),(15396,2273),(15420,2276),(15460,2283),(15468,2285),(15532,2291),(15564,2296),(15592,2302),(15680,2310),(15688,2311),(15780,2325),(15868,2338),(15916,2346)]
theorem paidJ81K2 : PrimeHeightJob row job81 (job81.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K2
def capsJ81K3 : List (ℕ×ℕ) := [(13172,1969),(13216,1977),(13292,1983),(13360,1995),(13440,2005),(13536,2017),(13540,2018),(13584,2023),(13640,2031),(13648,2032),(13696,2042),(13740,2047),(13748,2049),(13816,2056),(13860,2061),(13896,2067),(13920,2070),(13960,2076),(13980,2079),(14000,2082),(14024,2086),(14068,2091),(14076,2092),(14112,2098),(14116,2099),(14180,2105),(14240,2115),(14284,2119),(14308,2122),(14320,2124),(14340,2128),(14368,2132),(14396,2136),(14404,2137),(14432,2142),(14460,2146),(14476,2150),(14496,2153),(14508,2154),(14520,2156),(14540,2159),(14564,2162),(14584,2166),(14604,2169),(14628,2171),(14644,2172),(14672,2174),(14688,2178),(14732,2184),(14772,2188),(14784,2190),(14840,2198),(14860,2203),(14884,2207),(14924,2213),(14928,2214),(14948,2218),(15000,2223),(15012,2226),(15052,2231),(15060,2232),(15108,2238),(15192,2246),(15276,2259),(15384,2272),(15488,2287)]
theorem paidJ81K3 : PrimeHeightJob row job81 (job81.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K3
def capsJ81K4 : List (ℕ×ℕ) := [(12944,1936),(13024,1948),(13096,1959),(13160,1967),(13176,1971),(13216,1977),(13292,1983),(13308,1985),(13312,1986),(13360,1995),(13384,2000),(13424,2004),(13476,2009),(13484,2011),(13500,2014),(13540,2018),(13584,2023),(13612,2028),(13664,2035),(13684,2038),(13688,2041),(13712,2044),(13752,2050),(13768,2051),(13836,2059),(13844,2060),(13896,2067),(13908,2069),(13948,2073),(13980,2079),(14004,2083),(14024,2086),(14068,2091),(14076,2092),(14112,2098),(14124,2100),(14172,2104),(14204,2109),(14224,2112),(14228,2113),(14252,2117),(14284,2119),(14308,2122),(14364,2130),(14408,2138),(14432,2142),(14448,2145),(14472,2149),(14484,2151),(14520,2156),(14564,2162),(14596,2168),(14656,2173),(14684,2177)]
theorem paidJ81K4 : PrimeHeightJob row job81 (job81.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K4
def capsJ82K0 : List (ℕ×ℕ) := [(12504,1878),(12564,1886),(12620,1894),(12676,1901),(12696,1904),(12740,1907),(12780,1915),(12816,1919),(12852,1924),(12888,1928),(12904,1930),(12924,1933),(12984,1944),(13028,1949),(13056,1953),(13064,1953),(13080,1955),(13144,1964),(13148,1965),(13172,1969),(13184,1973),(13192,1974),(13216,1977),(13232,1978),(13248,1981),(13312,1986),(13324,1988),(13360,1995),(13368,1997),(13400,2001),(13408,2003),(13424,2004),(13440,2005),(13480,2010),(13484,2011),(13540,2018),(13560,2021),(13580,2022),(13584,2023),(13604,2027),(13624,2030),(13652,2033),(13668,2036),(13680,2037),(13696,2042),(13740,2047),(13744,2048),(13768,2051),(13788,2053),(13808,2055),(13824,2058),(13860,2061),(13908,2069),(13920,2070),(13960,2076),(13980,2079),(14000,2082),(14016,2084),(14052,2090),(14076,2092),(14124,2100),(14184,2106),(14196,2108),(14284,2119),(14368,2132),(14396,2136)]
theorem paidJ82K0 : PrimeHeightJob row job82 (job82.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K0
def capsJ82K1 : List (ℕ×ℕ) := [(12196,1831),(12276,1843),(12340,1854),(12392,1861),(12472,1872),(12488,1875),(12508,1879),(12528,1883),(12560,1885),(12572,1888),(12616,1893),(12628,1896),(12644,1897),(12696,1904),(12740,1907),(12760,1912),(12804,1916),(12824,1921),(12860,1926),(12908,1931),(12924,1933),(12956,1940),(13012,1946),(13020,1947),(13028,1949),(13080,1955),(13116,1961),(13160,1967),(13172,1969),(13200,1975),(13232,1978),(13292,1983),(13312,1986),(13332,1990),(13380,1998),(13404,2002),(13440,2005),(13476,2009),(13484,2011),(13524,2017),(13584,2023),(13652,2033),(13680,2037),(13684,2038),(13744,2048),(13820,2057),(13908,2069),(13936,2072)]
theorem paidJ82K1 : PrimeHeightJob row job82 (job82.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K1 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K1.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K1
def capsJ82K2 : List (ℕ×ℕ) := [(11844,1787),(11912,1793),(11952,1802),(12040,1809),(12108,1822),(12200,1832),(12208,1833),(12264,1841),(12296,1847),(12324,1850),(12368,1860),(12392,1861),(12420,1865),(12472,1872),(12484,1874),(12500,1877),(12516,1880),(12528,1883),(12544,1884),(12560,1885),(12604,1890),(12616,1893),(12628,1896),(12672,1900),(12696,1904),(12708,1906),(12760,1912),(12780,1915),(12816,1919),(12852,1924),(12888,1928),(12924,1933),(12948,1937),(12964,1942),(12984,1944),(13020,1947),(13024,1948),(13064,1953),(13096,1959),(13144,1964),(13172,1969),(13176,1971),(13200,1975),(13240,1980),(13312,1986),(13368,1997),(13440,2005),(13516,2016),(13552,2020)]
theorem paidJ82K2 : PrimeHeightJob row job82 (job82.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K2
def capsJ82K3 : List (ℕ×ℕ) := [(11232,1702),(11264,1707),(11300,1712),(11340,1716),(11380,1723),(11424,1728),(11464,1736),(11524,1742),(11536,1744),(11568,1748),(11580,1750),(11584,1752),(11608,1755),(11632,1758),(11640,1759),(11648,1761),(11688,1764),(11716,1769),(11724,1771),(11744,1776),(11764,1779),(11768,1780),(11792,1782),(11820,1784),(11844,1787),(11848,1788),(11860,1789),(11900,1791),(11928,1796),(11940,1799),(11944,1801),(11952,1802),(11980,1804),(12040,1809),(12048,1810),(12064,1814),(12084,1818),(12120,1824),(12152,1827),(12188,1829),(12196,1831),(12228,1836),(12264,1841),(12296,1847),(12324,1850),(12332,1852),(12348,1855),(12360,1858),(12392,1861),(12396,1862),(12420,1865),(12448,1868),(12456,1870),(12472,1872),(12480,1873),(12488,1875),(12516,1880),(12544,1884),(12560,1885),(12608,1891),(12620,1894),(12660,1897),(12708,1906),(12760,1912),(12816,1919),(12824,1921),(12828,1922),(12908,1931),(12984,1944),(13080,1955),(13172,1969),(13192,1974)]
theorem paidJ82K3 : PrimeHeightJob row job82 (job82.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K3
def capsJ83K1 : List (ℕ×ℕ) := [(10420,1585),(10480,1596),(10568,1604),(10632,1615),(10672,1619),(10680,1621),(10712,1626),(10720,1629),(10764,1635),(10772,1637),(10776,1638),(10820,1642),(10836,1645),(10844,1648),(10852,1650),(10896,1655),(10928,1659),(10936,1661),(10964,1663),(10996,1668),(11000,1669),(11052,1674),(11068,1678),(11088,1682),(11104,1685),(11116,1687),(11136,1690),(11140,1692),(11160,1693),(11188,1696),(11228,1701),(11240,1703),(11260,1706),(11264,1707),(11268,1708),(11288,1710),(11296,1711),(11300,1712),(11328,1715),(11340,1716),(11360,1719),(11368,1720),(11376,1722),(11380,1723),(11400,1725),(11416,1727),(11424,1728),(11432,1731),(11452,1733),(11464,1736),(11476,1737),(11504,1739),(11524,1742),(11528,1743),(11536,1744),(11564,1747),(11576,1749),(11584,1752),(11616,1756),(11620,1757),(11640,1759),(11688,1764),(11724,1771),(11760,1777),(11792,1782),(11844,1787),(11888,1790)]
theorem paidJ83K1 : PrimeHeightJob row job83 (job83.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K1
def capsJ83K3 : List (ℕ×ℕ) := [(9604,1473),(9684,1480),(9688,1481),(9744,1490),(9756,1492),(9796,1499),(9816,1502),(9820,1503),(9848,1505),(9868,1507),(9900,1511),(9904,1513),(9920,1514),(9932,1515),(9944,1517),(9960,1521),(9972,1525),(9988,1529),(10000,1530),(10012,1532),(10016,1533),(10052,1535),(10056,1536),(10064,1538),(10080,1540),(10084,1542),(10092,1543),(10104,1545),(10108,1546),(10112,1547),(10120,1548),(10132,1549),(10144,1550),(10152,1551),(10168,1553),(10176,1554),(10188,1556),(10216,1558),(10220,1559),(10232,1561),(10248,1563),(10252,1564),(10276,1566),(10308,1570),(10352,1575),(10356,1576),(10372,1579),(10380,1581),(10388,1582),(10420,1585),(10424,1586),(10428,1587),(10448,1591),(10460,1593),(10472,1594),(10476,1595),(10496,1597),(10504,1597),(10508,1598),(10532,1601),(10568,1604),(10576,1606),(10584,1607),(10588,1609),(10596,1610),(10616,1612),(10628,1614),(10632,1615),(10664,1618),(10672,1619),(10680,1621),(10712,1626),(10720,1629),(10740,1632),(10748,1633),(10764,1635),(10768,1636),(10772,1637),(10776,1638),(10800,1640),(10820,1642),(10836,1645),(10848,1649),(10852,1650),(10860,1651),(10892,1654),(10904,1657),(10912,1658),(10928,1659),(10932,1660),(10964,1663),(10972,1665),(10980,1666),(11032,1671),(11044,1673),(11052,1674),(11076,1680),(11088,1682),(11104,1685),(11116,1687),(11160,1693),(11208,1700),(11232,1702)]
theorem paidJ83K3 : PrimeHeightJob row job83 (job83.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K3
def capsJ84K0 : List (ℕ×ℕ) := [(9076,1401),(9092,1404),(9128,1408),(9160,1413),(9212,1418),(9224,1420),(9240,1421),(9256,1425),(9288,1430),(9328,1436),(9332,1437),(9352,1440),(9364,1441),(9372,1443),(9408,1446),(9440,1452),(9452,1453),(9484,1457),(9520,1461),(9560,1467),(9600,1472),(9604,1473),(9636,1476),(9640,1477),(9700,1483),(9736,1489),(9740,1490),(9780,1496),(9820,1503),(9868,1507),(9888,1509),(9920,1514),(9960,1521),(9972,1525),(9976,1527),(9984,1528),(9988,1529),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10100,1544),(10112,1547),(10132,1549),(10144,1550)]
theorem paidJ84K0 : PrimeHeightJob row job84 (job84.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K0
def capsJ86K3 : List (ℕ×ℕ) := [(5670,897),(5726,906),(5762,913),(5802,920),(5836,924),(5888,932),(5958,940),(5976,944),(6006,948),(6026,952),(6040,953),(6060,956),(6102,963),(6172,969),(6182,971),(6250,980),(6330,993),(6414,1005),(6492,1019),(6570,1031),(6653,1044)]
theorem paidJ86K3 : PrimeHeightJob row job86 (job86.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K3 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K3.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K3
end ClosedCusp.HighWheel.CommonWheel244At12

namespace ClosedCusp.HighWheel.CommonWheel244At12
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(81,1),(81,2),(81,3),(81,4),(82,0),(82,1),(82,2),(82,3),(83,1),(83,3),(84,0),(86,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job81=b := Option.some.inj jb
    subst b
    change job81.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ81K1
  rcases hp with rfl | hp
  · have e : job81=b := Option.some.inj jb
    subst b
    change job81.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ81K2
  rcases hp with rfl | hp
  · have e : job81=b := Option.some.inj jb
    subst b
    change job81.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ81K3
  rcases hp with rfl | hp
  · have e : job81=b := Option.some.inj jb
    subst b
    change job81.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ81K4
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K0
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K1
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K2
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K3
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K1
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K3
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K0
  subst pair
  have e : job86=b := Option.some.inj jb
  subst b
  change job86.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ86K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At12

namespace ClosedCusp.HighWheel.CommonWheel244At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ86K4 : List (ℕ×ℕ) := [(5492,874),(5496,875),(5502,876),(5532,877),(5558,882),(5598,886),(5634,892),(5678,898),(5720,905),(5756,912),(5790,917),(5820,923),(5868,927),(5900,933),(5958,940),(6006,948),(6054,955),(6114,964),(6192,974),(6234,979)]
theorem paidJ86K4 : PrimeHeightJob row job86 (job86.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K4 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K4.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K4
def capsJ86K5 : List (ℕ×ℕ) := [(5454,870),(5472,873),(5532,877),(5600,887),(5664,896),(5732,908),(5762,913),(5775,917),(5806,920),(5856,925),(5880,929),(5944,937),(5976,944),(6040,953),(6092,960)]
theorem paidJ86K5 : PrimeHeightJob row job86 (job86.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K5 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K5.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K5
def capsJ87K0 : List (ℕ×ℕ) := [(5370,860),(5402,863),(5454,870),(5532,877),(5616,889),(5664,896),(5708,903),(5762,913),(5810,922),(5880,929),(5944,937),(6006,948)]
theorem paidJ87K0 : PrimeHeightJob row job87 (job87.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K0
def capsJ87K1 : List (ℕ×ℕ) := [(5112,819),(5138,825),(5186,831),(5234,837),(5286,846),(5348,855),(5364,857),(5376,861),(5420,864),(5424,865),(5466,871),(5521,877),(5534,878),(5612,888),(5640,893),(5690,901),(5762,913),(5842,925),(5910,934)]
theorem paidJ87K1 : PrimeHeightJob row job87 (job87.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K1
def capsJ87K2 : List (ℕ×ℕ) := [(4838,780),(4878,785),(4908,791),(4950,796),(4984,803),(5026,808),(5068,814),(5072,815),(5090,817),(5124,821),(5130,823),(5138,825),(5176,828),(5190,832),(5222,835),(5266,842),(5299,849),(5328,853),(5366,859),(5424,865),(5496,875),(5598,886),(5612,888)]
theorem paidJ87K2 : PrimeHeightJob row job87 (job87.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K2
def capsJ87K3 : List (ℕ×ℕ) := [(4714,760),(4734,765),(4746,768),(4772,770),(4790,773),(4806,777),(4838,780),(4878,785),(4908,791),(4928,793),(4944,794),(4950,796),(4956,797),(4960,799),(4970,800),(4974,801),(4980,802),(4984,803),(4996,804),(5010,806),(5026,808),(5032,809),(5042,811),(5066,813),(5090,817),(5124,821),(5138,825),(5180,829),(5222,835),(5266,842),(5299,849),(5310,850)]
theorem paidJ87K3 : PrimeHeightJob row job87 (job87.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K3 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K3.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K3
def capsJ87K4 : List (ℕ×ℕ) := [(4626,745),(4686,756),(4714,760),(4734,765),(4746,768),(4790,773),(4800,775),(4806,777),(4838,780),(4878,785),(4896,788),(4924,792),(4946,795),(4960,799),(4970,800),(4996,804),(4999,805),(5032,809),(5042,811),(5064,813),(5068,814),(5118,820),(5176,828)]
theorem paidJ87K4 : PrimeHeightJob row job87 (job87.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K4
def capsJ88K0 : List (ℕ×ℕ) := [(4626,745),(4678,756),(4714,760),(4746,768),(4790,773),(4800,775),(4806,777),(4838,780),(4878,785),(4924,792),(4946,795),(4970,800),(4996,804),(5032,809),(5042,811)]
theorem paidJ88K0 : PrimeHeightJob row job88 (job88.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K0
def capsJ88K1 : List (ℕ×ℕ) := [(4360,707),(4396,713),(4427,717),(4451,724),(4482,727),(4508,732),(4552,737),(4566,738),(4606,742),(4622,744),(4632,747),(4646,752),(4670,755),(4712,759),(4720,763),(4734,765),(4754,769),(4776,771),(4790,773),(4802,776),(4838,780),(4890,786),(4928,793),(4970,800),(5012,807),(5032,809)]
theorem paidJ88K1 : PrimeHeightJob row job88 (job88.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K1
def capsJ88K2 : List (ℕ×ℕ) := [(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4308,697),(4333,702),(4360,707),(4382,711),(4412,715),(4436,720),(4452,724),(4470,726),(4494,728),(4504,731),(4512,733),(4542,735),(4584,741),(4632,747),(4686,756),(4728,764),(4772,770)]
theorem paidJ88K2 : PrimeHeightJob row job88 (job88.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K2
def capsJ88K3 : List (ℕ×ℕ) := [(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4536,734)]
theorem paidJ88K3 : PrimeHeightJob row job88 (job88.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K3
def capsJ88K4 : List (ℕ×ℕ) := [(3920,640),(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4326,700),(4382,711),(4410,715)]
theorem paidJ88K4 : PrimeHeightJob row job88 (job88.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K4
end ClosedCusp.HighWheel.CommonWheel244At24

namespace ClosedCusp.HighWheel.CommonWheel244At24
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(86,4),(86,5),(87,0),(87,1),(87,2),(87,3),(87,4),(88,0),(88,1),(88,2),(88,3),(88,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job87=b := Option.some.inj jb
    subst b
    change job87.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ87K1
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
  subst pair
  have e : job88=b := Option.some.inj jb
  subst b
  change job88.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ88K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At24

namespace ClosedCusp.HighWheel.CommonWheel244At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ88K5 : List (ℕ×ℕ) := [(3872,631),(3908,637),(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4298,695)]
theorem paidJ88K5 : PrimeHeightJob row job88 (job88.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K5
def capsJ89K0 : List (ℕ×ℕ) := [(3716,612),(3752,616),(3788,621),(3834,627),(3894,635),(3912,638),(3946,644),(3972,649),(3995,652),(4020,657),(4032,659),(4044,662),(4070,666),(4104,670),(4156,676),(4208,685),(4230,687)]
theorem paidJ89K0 : PrimeHeightJob row job89 (job89.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K0
def capsJ89K1 : List (ℕ×ℕ) := [(3518,581),(3532,584),(3552,587),(3572,590),(3586,593),(3620,596),(3656,601),(3680,606),(3684,607),(3700,608),(3714,611),(3716,612),(3736,613),(3766,617),(3792,622),(3820,626),(3872,631),(3916,639),(3966,647),(4010,655),(4044,662),(4065,665)]
theorem paidJ89K1 : PrimeHeightJob row job89 (job89.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K1
def capsJ89K2 : List (ℕ×ℕ) := [(3428,569),(3446,572),(3458,574),(3504,577),(3518,581),(3542,585),(3572,590),(3576,591),(3586,593),(3618,595),(3656,601),(3660,602),(3668,604),(3684,607),(3700,608),(3716,612),(3741,614),(3750,615),(3761,617),(3788,621),(3834,627),(3871,631)]
theorem paidJ89K2 : PrimeHeightJob row job89 (job89.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K2
def capsJ89K3 : List (ℕ×ℕ) := [(3337,555),(3347,556),(3354,559),(3360,560),(3372,561),(3390,563),(3410,566),(3438,570),(3458,574),(3510,578),(3526,583),(3542,585),(3546,586),(3558,588),(3576,591),(3612,594),(3648,600),(3674,605),(3710,610),(3750,615)]
theorem paidJ89K3 : PrimeHeightJob row job89 (job89.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K3 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K3.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K3
def capsJ89K4 : List (ℕ×ℕ) := [(3162,529),(3180,531),(3204,534),(3222,538),(3246,541),(3278,545),(3324,551),(3342,555),(3348,558),(3354,559),(3360,560),(3372,561),(3376,562),(3394,564),(3416,567),(3438,570),(3458,574),(3489,576),(3504,577),(3542,585),(3576,591),(3630,597),(3656,601)]
theorem paidJ89K4 : PrimeHeightJob row job89 (job89.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K4
def capsJ89K5 : List (ℕ×ℕ) := [(3014,504),(3056,509),(3102,515),(3108,516),(3136,522),(3150,524),(3156,527),(3162,529),(3180,531),(3182,532),(3204,534),(3210,535),(3216,537),(3222,538),(3236,539),(3240,540),(3246,541),(3260,542),(3278,545),(3290,548),(3312,549),(3320,550),(3337,555),(3347,556),(3348,558),(3360,560),(3376,562),(3390,563),(3398,565),(3416,567),(3444,571),(3462,575)]
theorem paidJ89K5 : PrimeHeightJob row job89 (job89.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K5 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K5.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K5
def capsJ89K6 : List (ℕ×ℕ) := [(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3282,546)]
theorem paidJ89K6 : PrimeHeightJob row job89 (job89.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K6 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K6.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K6
def capsJ89K7 : List (ℕ×ℕ) := [(2846,479),(2874,481),(2906,485),(2946,491),(2982,496),(2990,499),(3002,502),(3014,504),(3034,506),(3054,508),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3204,534)]
theorem paidJ89K7 : PrimeHeightJob row job89 (job89.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K7 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K7.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K7
def capsJ89K8 : List (ℕ×ℕ) := [(2740,462),(2762,465),(2792,469),(2826,475),(2874,481),(2906,485),(2934,489),(2946,491),(2972,495),(2986,498),(3024,505),(3072,511),(3109,517)]
theorem paidJ89K8 : PrimeHeightJob row job89 (job89.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K8 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K8.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K8
def capsJ90K0 : List (ℕ×ℕ) := [(2702,457),(2716,459),(2740,462),(2772,466),(2808,472),(2828,476),(2840,478),(2870,480),(2906,485),(2940,490),(2982,496)]
theorem paidJ90K0 : PrimeHeightJob row job90 (job90.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K0
def capsJ90K1 : List (ℕ×ℕ) := [(2562,434),(2582,436),(2594,439),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(2948,492)]
theorem paidJ90K1 : PrimeHeightJob row job90 (job90.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K1
end ClosedCusp.HighWheel.CommonWheel244At36

namespace ClosedCusp.HighWheel.CommonWheel244At36
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(88,5),(89,0),(89,1),(89,2),(89,3),(89,4),(89,5),(89,6),(89,7),(89,8),(90,0),(90,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job89=b := Option.some.inj jb
    subst b
    change job89.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ89K2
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
  subst pair
  have e : job90=b := Option.some.inj jb
  subst b
  change job90.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ90K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At36

namespace ClosedCusp.HighWheel.CommonWheel244At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ90K2 : List (ℕ×ℕ) := [(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2798,470)]
theorem paidJ90K2 : PrimeHeightJob row job90 (job90.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K2
def capsJ90K3 : List (ℕ×ℕ) := [(2450,413),(2480,419),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2722,460)]
theorem paidJ90K3 : PrimeHeightJob row job90 (job90.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K3
def capsJ90K4 : List (ℕ×ℕ) := [(2318,393),(2336,397),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2590,438),(2614,443),(2640,447),(2650,450)]
theorem paidJ90K4 : PrimeHeightJob row job90 (job90.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K4
def capsJ90K5 : List (ℕ×ℕ) := [(2312,392),(2330,396),(2360,400),(2386,405),(2430,409),(2466,417),(2490,423),(2506,427),(2526,428)]
theorem paidJ90K5 : PrimeHeightJob row job90 (job90.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K5
def capsJ91K0 : List (ℕ×ℕ) := [(2194,377),(2220,380),(2252,384),(2296,390),(2310,391),(2342,398),(2376,403),(2390,406),(2404,407),(2430,409),(2476,418),(2502,426),(2506,427)]
theorem paidJ91K0 : PrimeHeightJob row job91 (job91.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K0
def capsJ91K1 : List (ℕ×ℕ) := [(2126,366),(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2380,404)]
theorem paidJ91K1 : PrimeHeightJob row job91 (job91.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K1
def capsJ91K2 : List (ℕ×ℕ) := [(2072,359),(2076,360),(2086,361),(2102,363),(2120,365),(2148,369),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2318,393)]
theorem paidJ91K2 : PrimeHeightJob row job91 (job91.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K2
def capsJ94K0 : List (ℕ×ℕ) := [(1370,240),(1387,243),(1410,246),(1436,250),(1460,255),(1482,258)]
theorem paidJ94K0 : PrimeHeightJob row job94 (job94.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K0
def capsJ94K1 : List (ℕ×ℕ) := [(1340,233),(1362,237),(1376,241),(1398,244),(1421,248),(1448,252),(1470,256)]
theorem paidJ94K1 : PrimeHeightJob row job94 (job94.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K1
def capsJ94K2 : List (ℕ×ℕ) := [(1302,227),(1322,231),(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1436,250)]
theorem paidJ94K2 : PrimeHeightJob row job94 (job94.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K2
def capsJ94K3 : List (ℕ×ℕ) := [(1232,217),(1248,219),(1266,222),(1284,225),(1314,229),(1344,234),(1362,237),(1387,243),(1398,244)]
theorem paidJ94K3 : PrimeHeightJob row job94 (job94.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K3
def capsJ94K4 : List (ℕ×ℕ) := [(1172,206),(1190,209),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1322,231)]
theorem paidJ94K4 : PrimeHeightJob row job94 (job94.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K4
end ClosedCusp.HighWheel.CommonWheel244At48

namespace ClosedCusp.HighWheel.CommonWheel244At48
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(90,2),(90,3),(90,4),(90,5),(91,0),(91,1),(91,2),(94,0),(94,1),(94,2),(94,3),(94,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job90=b := Option.some.inj jb
    subst b
    change job90.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ90K2
  rcases hp with rfl | hp
  · have e : job90=b := Option.some.inj jb
    subst b
    change job90.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ90K3
  rcases hp with rfl | hp
  · have e : job90=b := Option.some.inj jb
    subst b
    change job90.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ90K4
  rcases hp with rfl | hp
  · have e : job90=b := Option.some.inj jb
    subst b
    change job90.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ90K5
  rcases hp with rfl | hp
  · have e : job91=b := Option.some.inj jb
    subst b
    change job91.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ91K0
  rcases hp with rfl | hp
  · have e : job91=b := Option.some.inj jb
    subst b
    change job91.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ91K1
  rcases hp with rfl | hp
  · have e : job91=b := Option.some.inj jb
    subst b
    change job91.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ91K2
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
  subst pair
  have e : job94=b := Option.some.inj jb
  subst b
  change job94.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ94K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At48

namespace ClosedCusp.HighWheel.CommonWheel244At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ94K5 : List (ℕ×ℕ) := [(1152,204),(1164,205),(1186,208),(1200,211),(1218,214),(1232,217),(1254,220)]
theorem paidJ94K5 : PrimeHeightJob row job94 (job94.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K5
def capsJ95K0 : List (ℕ×ℕ) := [(1130,200),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1248,219)]
theorem paidJ95K0 : PrimeHeightJob row job95 (job95.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K0
def capsJ95K1 : List (ℕ×ℕ) := [(1106,195),(1116,197),(1124,199),(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1219,215)]
theorem paidJ95K1 : PrimeHeightJob row job95 (job95.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K1
def capsJ95K2 : List (ℕ×ℕ) := [(1046,186),(1056,188),(1068,189),(1080,191),(1098,194),(1116,197),(1130,200),(1148,203),(1172,206),(1190,209)]
theorem paidJ95K2 : PrimeHeightJob row job95 (job95.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K2
def capsJ95K3 : List (ℕ×ℕ) := [(998,178),(1010,180),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1130,200)]
theorem paidJ95K3 : PrimeHeightJob row job95 (job95.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K3
def capsJ95K4 : List (ℕ×ℕ) := [(976,174),(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1068,189)]
theorem paidJ95K4 : PrimeHeightJob row job95 (job95.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K4
def capsJ96K0 : List (ℕ×ℕ) := [(968,173),(980,175),(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1044,186)]
theorem paidJ96K0 : PrimeHeightJob row job96 (job96.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K0
def capsJ96K1 : List (ℕ×ℕ) := [(952,170),(968,173),(990,176),(1010,180),(1026,184),(1043,186)]
theorem paidJ96K1 : PrimeHeightJob row job96 (job96.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K1
def capsJ96K2 : List (ℕ×ℕ) := [(890,161),(900,162),(908,164),(930,166),(952,170),(976,174),(998,178),(1013,181)]
theorem paidJ96K2 : PrimeHeightJob row job96 (job96.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K2
def capsJ96K3 : List (ℕ×ℕ) := [(848,154),(852,155),(860,156),(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171)]
theorem paidJ96K3 : PrimeHeightJob row job96 (job96.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K3
def capsJ96K4 : List (ℕ×ℕ) := [(828,151),(838,152),(848,154),(860,156),(872,158),(886,160),(902,163),(908,164)]
theorem paidJ96K4 : PrimeHeightJob row job96 (job96.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K4
def capsJ96K5 : List (ℕ×ℕ) := [(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160)]
theorem paidJ96K5 : PrimeHeightJob row job96 (job96.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K5
end ClosedCusp.HighWheel.CommonWheel244At60

namespace ClosedCusp.HighWheel.CommonWheel244At60
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(94,5),(95,0),(95,1),(95,2),(95,3),(95,4),(96,0),(96,1),(96,2),(96,3),(96,4),(96,5)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job95=b := Option.some.inj jb
    subst b
    change job95.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ95K3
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
  subst pair
  have e : job96=b := Option.some.inj jb
  subst b
  change job96.block.steps[5]?=some s at st
  simpa only [st,Option.getD_some] using paidJ96K5
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At60

namespace ClosedCusp.HighWheel.CommonWheel244At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ97K0 : List (ℕ×ℕ) := [(810,147),(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160)]
theorem paidJ97K0 : PrimeHeightJob row job97 (job97.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K0
def capsJ97K1 : List (ℕ×ℕ) := [(762,139),(770,141),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(863,157)]
theorem paidJ97K1 : PrimeHeightJob row job97 (job97.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K1
def capsJ97K2 : List (ℕ×ℕ) := [(720,132),(726,133),(732,134),(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(816,149)]
theorem paidJ97K2 : PrimeHeightJob row job97 (job97.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K2
def capsJ97K3 : List (ℕ×ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(738,135),(750,137),(762,139),(770,141),(776,142)]
theorem paidJ97K3 : PrimeHeightJob row job97 (job97.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K3
def capsJ97K4 : List (ℕ×ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(754,138)]
theorem paidJ97K4 : PrimeHeightJob row job97 (job97.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K4
def capsJ98K0 : List (ℕ×ℕ) := [(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135)]
theorem paidJ98K0 : PrimeHeightJob row job98 (job98.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K0
def capsJ98K1 : List (ℕ×ℕ) := [(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135)]
theorem paidJ98K1 : PrimeHeightJob row job98 (job98.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K1
def capsJ98K2 : List (ℕ×ℕ) := [(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(695,129)]
theorem paidJ98K2 : PrimeHeightJob row job98 (job98.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K2
def capsJ98K3 : List (ℕ×ℕ) := [(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122)]
theorem paidJ98K3 : PrimeHeightJob row job98 (job98.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K3
def capsJ98K4 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118)]
theorem paidJ98K4 : PrimeHeightJob row job98 (job98.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K4
def capsJ98K5 : List (ℕ×ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(625,116)]
theorem paidJ98K5 : PrimeHeightJob row job98 (job98.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K5
def capsJ99K0 : List (ℕ×ℕ) := [(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(620,115)]
theorem paidJ99K0 : PrimeHeightJob row job99 (job99.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K0
end ClosedCusp.HighWheel.CommonWheel244At72

namespace ClosedCusp.HighWheel.CommonWheel244At72
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(97,0),(97,1),(97,2),(97,3),(97,4),(98,0),(98,1),(98,2),(98,3),(98,4),(98,5),(99,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job97=b := Option.some.inj jb
    subst b
    change job97.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ97K4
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
  subst pair
  have e : job99=b := Option.some.inj jb
  subst b
  change job99.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ99K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At72

namespace ClosedCusp.HighWheel.CommonWheel244At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ99K1 : List (ℕ×ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(594,110)]
theorem paidJ99K1 : PrimeHeightJob row job99 (job99.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K1
def capsJ99K2 : List (ℕ×ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(561,106)]
theorem paidJ99K2 : PrimeHeightJob row job99 (job99.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K2
def capsJ99K3 : List (ℕ×ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102)]
theorem paidJ99K3 : PrimeHeightJob row job99 (job99.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K3
def capsJ99K4 : List (ℕ×ℕ) := [(492,93),(504,94),(516,97),(524,99),(534,100)]
theorem paidJ99K4 : PrimeHeightJob row job99 (job99.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K4
def capsJ100K0 : List (ℕ×ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(521,99)]
theorem paidJ100K0 : PrimeHeightJob row job100 (job100.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K0
def capsJ100K1 : List (ℕ×ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(504,94)]
theorem paidJ100K1 : PrimeHeightJob row job100 (job100.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K1
def capsJ100K2 : List (ℕ×ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91)]
theorem paidJ100K2 : PrimeHeightJob row job100 (job100.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K2
def capsJ100K3 : List (ℕ×ℕ) := [(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89)]
theorem paidJ100K3 : PrimeHeightJob row job100 (job100.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K3
def capsJ100K4 : List (ℕ×ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(454,88)]
theorem paidJ100K4 : PrimeHeightJob row job100 (job100.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K4
def capsJ101K0 : List (ℕ×ℕ) := [(410,78),(420,79),(426,81),(432,82),(438,83)]
theorem paidJ101K0 : PrimeHeightJob row job101 (job101.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K0
def capsJ101K1 : List (ℕ×ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82)]
theorem paidJ101K1 : PrimeHeightJob row job101 (job101.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K1
def capsJ101K2 : List (ℕ×ℕ) := [(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ101K2 : PrimeHeightJob row job101 (job101.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K2
end ClosedCusp.HighWheel.CommonWheel244At84

namespace ClosedCusp.HighWheel.CommonWheel244At84
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(99,1),(99,2),(99,3),(99,4),(100,0),(100,1),(100,2),(100,3),(100,4),(101,0),(101,1),(101,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job100=b := Option.some.inj jb
    subst b
    change job100.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ100K0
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
  subst pair
  have e : job101=b := Option.some.inj jb
  subst b
  change job101.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ101K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At84

namespace ClosedCusp.HighWheel.CommonWheel244At96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ101K3 : List (ℕ×ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(397,77)]
theorem paidJ101K3 : PrimeHeightJob row job101 (job101.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K3
def capsJ101K4 : List (ℕ×ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74)]
theorem paidJ101K4 : PrimeHeightJob row job101 (job101.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K4
def capsJ101K5 : List (ℕ×ℕ) := [(350,67),(354,68),(362,69),(366,70)]
theorem paidJ101K5 : PrimeHeightJob row job101 (job101.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K5
def capsJ102K0 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(366,70)]
theorem paidJ102K0 : PrimeHeightJob row job102 (job102.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K0
def capsJ102K1 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(349,67)]
theorem paidJ102K1 : PrimeHeightJob row job102 (job102.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K1
def capsJ102K2 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(341,66)]
theorem paidJ102K2 : PrimeHeightJob row job102 (job102.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K2
def capsJ102K3 : List (ℕ×ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(329,64)]
theorem paidJ102K3 : PrimeHeightJob row job102 (job102.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K3
def capsJ102K4 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(312,62)]
theorem paidJ102K4 : PrimeHeightJob row job102 (job102.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K4
def capsJ103K0 : List (ℕ×ℕ) := [(278,56),(288,57),(300,59),(307,61)]
theorem paidJ103K0 : PrimeHeightJob row job103 (job103.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K0
def capsJ103K1 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(296,58)]
theorem paidJ103K1 : PrimeHeightJob row job103 (job103.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K1
def capsJ103K2 : List (ℕ×ℕ) := [(270,54),(272,55),(278,56),(288,57)]
theorem paidJ103K2 : PrimeHeightJob row job103 (job103.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K2
def capsJ103K3 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(281,57)]
theorem paidJ103K3 : PrimeHeightJob row job103 (job103.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K3
end ClosedCusp.HighWheel.CommonWheel244At96

namespace ClosedCusp.HighWheel.CommonWheel244At96
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(101,3),(101,4),(101,5),(102,0),(102,1),(102,2),(102,3),(102,4),(103,0),(103,1),(103,2),(103,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job102=b := Option.some.inj jb
    subst b
    change job102.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ102K1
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
  subst pair
  have e : job103=b := Option.some.inj jb
  subst b
  change job103.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ103K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At96

namespace ClosedCusp.HighWheel.CommonWheel244At108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ103K4 : List (ℕ×ℕ) := [(246,50),(252,51),(260,52),(266,53)]
theorem paidJ103K4 : PrimeHeightJob row job103 (job103.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K4
def capsJ104K0 : List (ℕ×ℕ) := [(240,48),(242,49),(246,50),(252,51),(258,52)]
theorem paidJ104K0 : PrimeHeightJob row job104 (job104.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K0
def capsJ104K1 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51)]
theorem paidJ104K1 : PrimeHeightJob row job104 (job104.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K1
def capsJ104K2 : List (ℕ×ℕ) := [(230,47),(240,48),(245,50)]
theorem paidJ104K2 : PrimeHeightJob row job104 (job104.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K2
def capsJ104K3 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47),(240,48)]
theorem paidJ104K3 : PrimeHeightJob row job104 (job104.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K3
def capsJ104K4 : List (ℕ×ℕ) := [(210,43),(216,45),(218,46),(227,47)]
theorem paidJ104K4 : PrimeHeightJob row job104 (job104.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K4
def capsJ105K0 : List (ℕ×ℕ) := [(210,43),(216,45),(217,46)]
theorem paidJ105K0 : PrimeHeightJob row job105 (job105.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K0
def capsJ105K1 : List (ℕ×ℕ) := [(200,42),(210,43),(215,45)]
theorem paidJ105K1 : PrimeHeightJob row job105 (job105.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K1
def capsJ105K2 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43)]
theorem paidJ105K2 : PrimeHeightJob row job105 (job105.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K2
def capsJ105K3 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(205,43)]
theorem paidJ105K3 : PrimeHeightJob row job105 (job105.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K3
def capsJ105K4 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(193,41)]
theorem paidJ105K4 : PrimeHeightJob row job105 (job105.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K4
def capsJ105K5 : List (ℕ×ℕ) := [(176,37),(182,38),(183,39)]
theorem paidJ105K5 : PrimeHeightJob row job105 (job105.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K5
end ClosedCusp.HighWheel.CommonWheel244At108

namespace ClosedCusp.HighWheel.CommonWheel244At108
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(103,4),(104,0),(104,1),(104,2),(104,3),(104,4),(105,0),(105,1),(105,2),(105,3),(105,4),(105,5)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job104=b := Option.some.inj jb
    subst b
    change job104.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ104K3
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
  subst pair
  have e : job105=b := Option.some.inj jb
  subst b
  change job105.block.steps[5]?=some s at st
  simpa only [st,Option.getD_some] using paidJ105K5
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At108

namespace ClosedCusp.HighWheel.CommonWheel244At120
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ106K0 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38)]
theorem paidJ106K0 : PrimeHeightJob row job106 (job106.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K0
def capsJ106K1 : List (ℕ×ℕ) := [(168,36),(176,37),(179,38)]
theorem paidJ106K1 : PrimeHeightJob row job106 (job106.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K1
def capsJ106K2 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(173,37)]
theorem paidJ106K2 : PrimeHeightJob row job106 (job106.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K2
def capsJ106K3 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(162,35),(166,36)]
theorem paidJ106K3 : PrimeHeightJob row job106 (job106.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K3
def capsJ106K4 : List (ℕ×ℕ) := [(152,32),(156,33)]
theorem paidJ106K4 : PrimeHeightJob row job106 (job106.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K4
def capsJ107K0 : List (ℕ×ℕ) := [(146,31),(152,32),(154,33)]
theorem paidJ107K0 : PrimeHeightJob row job107 (job107.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K0
def capsJ107K1 : List (ℕ×ℕ) := [(140,30),(146,31),(152,32)]
theorem paidJ107K1 : PrimeHeightJob row job107 (job107.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K1
def capsJ107K2 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(149,32)]
theorem paidJ107K2 : PrimeHeightJob row job107 (job107.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K2
def capsJ107K3 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30)]
theorem paidJ107K3 : PrimeHeightJob row job107 (job107.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K3
def capsJ107K4 : List (ℕ×ℕ) := [(126,27),(130,28),(134,29)]
theorem paidJ107K4 : PrimeHeightJob row job107 (job107.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K4
def capsJ107K5 : List (ℕ×ℕ) := [(126,27),(130,28)]
theorem paidJ107K5 : PrimeHeightJob row job107 (job107.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K5
def capsJ108K0 : List (ℕ×ℕ) := [(120,26),(126,27),(128,28)]
theorem paidJ108K0 : PrimeHeightJob row job108 (job108.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K0
end ClosedCusp.HighWheel.CommonWheel244At120

namespace ClosedCusp.HighWheel.CommonWheel244At120
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(106,0),(106,1),(106,2),(106,3),(106,4),(107,0),(107,1),(107,2),(107,3),(107,4),(107,5),(108,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job106=b := Option.some.inj jb
    subst b
    change job106.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ106K4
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
  subst pair
  have e : job108=b := Option.some.inj jb
  subst b
  change job108.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ108K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At120

namespace ClosedCusp.HighWheel.CommonWheel244At132
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ108K1 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27)]
theorem paidJ108K1 : PrimeHeightJob row job108 (job108.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K1
def capsJ108K2 : List (ℕ×ℕ) := [(110,24),(114,25),(119,26)]
theorem paidJ108K2 : PrimeHeightJob row job108 (job108.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K2
def capsJ108K3 : List (ℕ×ℕ) := [(110,24),(114,25)]
theorem paidJ108K3 : PrimeHeightJob row job108 (job108.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K3
def capsJ108K4 : List (ℕ×ℕ) := [(110,24)]
theorem paidJ108K4 : PrimeHeightJob row job108 (job108.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K4
def capsJ109K0 : List (ℕ×ℕ) := [(110,24)]
theorem paidJ109K0 : PrimeHeightJob row job109 (job109.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K0
def capsJ109K1 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ109K1 : PrimeHeightJob row job109 (job109.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K1
def capsJ109K2 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ109K2 : PrimeHeightJob row job109 (job109.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K2
def capsJ109K3 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ109K3 : PrimeHeightJob row job109 (job109.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K3
def capsJ109K4 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem paidJ109K4 : PrimeHeightJob row job109 (job109.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K4
def capsJ109K5 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem paidJ109K5 : PrimeHeightJob row job109 (job109.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K5
def capsJ120K3 : List (ℕ×ℕ) := [(14,5)]
theorem paidJ120K3 : PrimeHeightJob row job120 (job120.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ120K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab .leaf .leaf)
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K3
def capsJ121K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
end ClosedCusp.HighWheel.CommonWheel244At132

namespace ClosedCusp.HighWheel.CommonWheel244At132
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(108,1),(108,2),(108,3),(108,4),(109,0),(109,1),(109,2),(109,3),(109,4),(109,5),(120,3),(121,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K0
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K1
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K2
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K3
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K4
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K5
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K3
  subst pair
  have e : job121=b := Option.some.inj jb
  subst b
  change job121.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ121K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At132

namespace ClosedCusp.HighWheel.CommonWheel244At144
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row244
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ121K3 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K3 : PrimeHeightJob row job121 (job121.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K3
def capsJ121K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K4 : PrimeHeightJob row job121 (job121.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K4
def capsJ122K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K0 : PrimeHeightJob row job122 (job122.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K0
def capsJ122K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K1 : PrimeHeightJob row job122 (job122.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K1
def capsJ122K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K2 : PrimeHeightJob row job122 (job122.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K2
def capsJ122K3 : List (ℕ×ℕ) := [(10,4)]
theorem paidJ122K3 : PrimeHeightJob row job122 (job122.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K3
def capsJ124K0 : List (ℕ×ℕ) := [(8,3)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 247 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
end ClosedCusp.HighWheel.CommonWheel244At144

namespace ClosedCusp.HighWheel.CommonWheel244At144
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(121,3),(121,4),(122,0),(122,1),(122,2),(122,3),(124,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K2
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K3
  subst pair
  have e : job124=b := Option.some.inj jb
  subst b
  change job124.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ124K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel244At144

namespace ClosedCusp.CommonWheel244All
open LegendreP2.Skeleton ActualS8Row244
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel244At0.indices, HighWheel.CommonWheel244At12.indices, HighWheel.CommonWheel244At24.indices, HighWheel.CommonWheel244At36.indices, HighWheel.CommonWheel244At48.indices, HighWheel.CommonWheel244At60.indices, HighWheel.CommonWheel244At72.indices, HighWheel.CommonWheel244At84.indices, HighWheel.CommonWheel244At96.indices, HighWheel.CommonWheel244At108.indices, HighWheel.CommonWheel244At120.indices, HighWheel.CommonWheel244At132.indices, HighWheel.CommonWheel244At144.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At72.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At84.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At96.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At108.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At120.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel244At132.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel244At144.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel244All
