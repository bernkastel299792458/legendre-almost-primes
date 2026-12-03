import RowWheel
import S8.RealRows.ActualS8Row240
import Caps73u4
import CapsGroup113
import CapsGroup127
import S8.RealRows.Remainder
import Caps67u4
import CapsGroup109
import Caps67u1
import Caps73u1
import CapsGroup97
namespace ClosedCusp.HighWheel.CommonWheel240At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ79K8 : List (ℕ×ℕ) := [(22480,3222),(22760,3262),(22900,3279),(23068,3301),(23168,3313),(23392,3340),(23424,3344),(23520,3355),(23696,3377),(23820,3395),(23848,3400),(23964,3412),(24120,3433),(24260,3449),(24368,3466),(24448,3474),(24652,3503),(24752,3517),(24852,3529),(25108,3566),(25232,3584),(25268,3591),(25356,3603),(25484,3618),(25512,3624),(25752,3654),(25772,3656),(25980,3685),(26256,3716),(26364,3730),(26532,3753),(26796,3789)]
theorem paidJ79K8 : PrimeHeightJob row job79 (job79.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K8 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K8.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K8
def capsJ79K9 : List (ℕ×ℕ) := [(21328,3067),(21520,3098),(21768,3126),(22012,3162),(22128,3175),(22292,3196),(22480,3222),(22556,3237),(22684,3250),(22860,3274),(22900,3279),(22992,3293),(23148,3308),(23168,3313),(23280,3329),(23492,3351),(23512,3354),(23696,3377),(23832,3396),(23964,3412),(24120,3433),(24288,3452),(24304,3457),(24528,3486),(24632,3499),(24772,3519),(24988,3548),(24996,3550),(25108,3566),(25232,3584),(25484,3618),(25772,3656),(26088,3697),(26256,3716)]
theorem paidJ79K9 : PrimeHeightJob row job79 (job79.block.steps[9]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K9 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K9.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K9
def capsJ79K10 : List (ℕ×ℕ) := [(20140,2913),(20244,2927),(20316,2940),(20416,2953),(20548,2968),(20700,2986),(20856,3008),(21064,3032),(21292,3062),(21492,3093),(21740,3122),(21768,3126),(21864,3139),(21924,3148),(22004,3161),(22092,3171),(22208,3184),(22292,3196),(22332,3202),(22472,3220),(22592,3240),(22716,3255),(22860,3274),(23016,3294),(23232,3319),(23480,3349),(23696,3377),(23964,3412),(24288,3452),(24632,3499),(24756,3518)]
theorem paidJ79K10 : PrimeHeightJob row job79 (job79.block.steps[10]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K10 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K10.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K10
def capsJ79K11 : List (ℕ×ℕ) := [(19584,2840),(19644,2848),(19712,2857),(19800,2865),(19884,2877),(19956,2891),(20076,2901),(20172,2917),(20280,2933),(20376,2948),(20500,2962),(20628,2980),(20808,3000),(21004,3026),(21184,3048),(21236,3055),(21292,3062),(21360,3071),(21408,3080),(21460,3086),(21492,3093),(21536,3099),(21560,3102),(21640,3110),(21696,3116),(21724,3120),(21816,3133),(21908,3145),(21992,3158),(22092,3171),(22208,3184),(22332,3202),(22476,3221),(22592,3240),(22716,3255),(22860,3274),(23016,3294),(23232,3319),(23480,3349)]
theorem paidJ79K11 : PrimeHeightJob row job79 (job79.block.steps[11]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K11 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K11.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K11
def capsJ79K12 : List (ℕ×ℕ) := [(19160,2774),(19272,2793),(19392,2810),(19472,2826),(19576,2839),(19696,2854),(19848,2872),(20024,2894),(20172,2917),(20316,2940),(20500,2962),(20584,2974),(20612,2977),(20628,2980),(20656,2983),(20700,2986),(20764,2993),(20812,3001),(20856,3008),(20924,3015),(20932,3017),(21004,3026),(21072,3035),(21136,3043),(21180,3046),(21292,3062),(21396,3078),(21492,3093),(21608,3107),(21740,3122),(21864,3139),(22012,3162),(22180,3182),(22392,3207),(22556,3237),(22760,3262),(22900,3279)]
theorem paidJ79K12 : PrimeHeightJob row job79 (job79.block.steps[12]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K12 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K12.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K12
def capsJ79K13 : List (ℕ×ℕ) := [(18216,2652),(18416,2675),(18604,2703),(18824,2732),(18892,2745),(19008,2763),(19184,2778),(19260,2791),(19348,2804),(19480,2828),(19488,2829),(19624,2844),(19664,2850),(19728,2858),(19740,2859),(19800,2865),(19856,2873),(19880,2876),(19956,2891),(20092,2906),(20208,2923),(20300,2936),(20316,2940),(20356,2944),(20400,2951),(20480,2959),(20552,2969),(20584,2974),(20628,2980),(20656,2983),(20744,2990),(20856,3008),(20992,3023),(21072,3035),(21136,3043),(21292,3062),(21328,3067),(21432,3082),(21460,3086),(21660,3111),(21864,3139),(22092,3171),(22292,3196)]
theorem paidJ79K13 : PrimeHeightJob row job79 (job79.block.steps[13]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K13 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K13.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K13
def capsJ79K14 : List (ℕ×ℕ) := [(17212,2516),(17280,2526),(17360,2536),(17436,2547),(17520,2559),(17620,2571),(17700,2584),(17796,2598),(17912,2612),(18044,2629),(18164,2645),(18316,2665),(18504,2688),(18568,2698),(18604,2703),(18636,2708),(18660,2713),(18688,2716),(18736,2720),(18800,2727),(18856,2737),(18880,2743),(18892,2745),(18924,2750),(18956,2755),(18984,2759),(19008,2763),(19056,2767),(19120,2771),(19160,2774),(19228,2788),(19308,2799),(19356,2806),(19404,2811),(19468,2825),(19528,2833),(19540,2835),(19620,2843),(19708,2856),(19824,2869),(19932,2886),(20076,2901),(20204,2922),(20316,2940),(20448,2957),(20612,2977),(20808,3000),(21032,3028),(21136,3043)]
theorem paidJ79K14 : PrimeHeightJob row job79 (job79.block.steps[14]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K14 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K14.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K14
def capsJ79K15 : List (ℕ×ℕ) := [(16820,2465),(16924,2482),(17016,2494),(17156,2511),(17316,2531),(17460,2551),(17496,2555),(17576,2565),(17652,2577),(17736,2591),(17840,2604),(18000,2622),(18112,2637),(18168,2645),(18208,2651),(18284,2662),(18424,2676),(18444,2680),(18544,2695),(18652,2712),(18804,2728),(18848,2736),(18900,2746),(18932,2752),(18944,2754),(18984,2759),(19052,2766),(19164,2775),(19228,2788),(19272,2793),(19384,2809),(19428,2817),(19504,2831),(19620,2843),(19740,2859),(19884,2877),(20016,2893),(20092,2906)]
theorem paidJ79K15 : PrimeHeightJob row job79 (job79.block.steps[15]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K15 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K15.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K15
def capsJ79K16 : List (ℕ×ℕ) := [(16388,2406),(16500,2422),(16596,2435),(16708,2453),(16860,2470),(16984,2491),(17008,2492),(17048,2499),(17148,2510),(17196,2514),(17264,2524),(17368,2538),(17376,2540),(17500,2556),(17648,2576),(17712,2587),(17776,2597),(17864,2606),(17964,2617),(17972,2619),(18064,2630),(18104,2635),(18228,2654),(18340,2669),(18368,2671),(18436,2678),(18528,2692),(18624,2705),(18688,2716),(18732,2719),(18772,2725),(18844,2735),(18928,2751),(18996,2762),(19160,2774),(19280,2796),(19416,2814),(19524,2832)]
theorem paidJ79K16 : PrimeHeightJob row job79 (job79.block.steps[16]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K16 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K16.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K16
def capsJ79K17 : List (ℕ×ℕ) := [(15696,2313),(15800,2330),(15900,2345),(16028,2358),(16176,2378),(16268,2394),(16340,2401),(16380,2405),(16444,2416),(16516,2425),(16560,2431),(16672,2448),(16704,2452),(16820,2465),(16892,2477),(16908,2479),(16924,2482),(16952,2485),(16968,2487),(17044,2498),(17104,2506),(17140,2509),(17252,2522),(17276,2525),(17368,2538),(17464,2553),(17500,2556),(17568,2564),(17588,2568),(17644,2575),(17708,2586),(17768,2595),(17840,2604),(17932,2616),(18044,2629),(18112,2637),(18168,2645),(18284,2662),(18444,2680),(18592,2702),(18788,2726),(18944,2754),(19008,2763)]
theorem paidJ79K17 : PrimeHeightJob row job79 (job79.block.steps[17]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ79K17 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ79K17.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job79 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ79K17
def capsJ80K0 : List (ℕ×ℕ) := [(15560,2295),(15688,2311),(15800,2330),(15924,2347),(16052,2364),(16148,2375),(16200,2382),(16228,2388),(16328,2400),(16440,2414),(16564,2432),(16684,2450),(16764,2457),(16840,2468),(16912,2480),(16984,2491),(17072,2500),(17192,2513),(17316,2531),(17404,2543),(17460,2551),(17464,2553),(17492,2554),(17532,2562),(17632,2572),(17712,2587),(17796,2598),(17908,2611),(18028,2626),(18164,2645),(18188,2649)]
theorem paidJ80K0 : PrimeHeightJob row job80 (job80.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K0
def capsJ80K1 : List (ℕ×ℕ) := [(14772,2188),(14868,2204),(14948,2218),(15040,2229),(15168,2244),(15316,2263),(15420,2276),(15468,2285),(15532,2291),(15672,2308),(15796,2329),(15876,2339),(15896,2344),(15924,2347),(15948,2352),(16036,2360),(16060,2366),(16132,2372),(16216,2386),(16328,2400),(16396,2408),(16440,2414),(16500,2422),(16564,2432),(16600,2436),(16620,2440),(16684,2450),(16696,2451),(16772,2459),(16860,2470),(16952,2485),(17020,2495),(17044,2498),(17164,2511),(17236,2519),(17304,2529),(17348,2535),(17448,2550),(17632,2572),(17796,2598),(18000,2622),(18028,2626)]
theorem paidJ80K1 : PrimeHeightJob row job80 (job80.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K1
end ClosedCusp.HighWheel.CommonWheel240At0

namespace ClosedCusp.HighWheel.CommonWheel240At0
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(79,8),(79,9),(79,10),(79,11),(79,12),(79,13),(79,14),(79,15),(79,16),(79,17),(80,0),(80,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job80=b := Option.some.inj jb
  subst b
  change job80.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ80K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At0

namespace ClosedCusp.HighWheel.CommonWheel240At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ80K2 : List (ℕ×ℕ) := [(14340,2128),(14404,2137),(14440,2143),(14484,2151),(14536,2158),(14584,2166),(14656,2173),(14732,2184),(14804,2195),(14880,2206),(14944,2217),(15020,2227),(15108,2238),(15216,2251),(15336,2267),(15444,2279),(15456,2281),(15464,2284),(15468,2285),(15484,2286),(15516,2288),(15532,2291),(15560,2295),(15576,2297),(15592,2302),(15624,2304),(15672,2308),(15720,2316),(15760,2323),(15780,2325),(15796,2329),(15836,2334),(15840,2334),(15880,2340),(15924,2347),(15972,2353),(16036,2360),(16104,2370),(16176,2378),(16244,2390),(16328,2400),(16432,2413),(16528,2427),(16632,2442),(16768,2458),(16900,2478),(16984,2491),(17124,2506)]
theorem paidJ80K2 : PrimeHeightJob row job80 (job80.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K2
def capsJ80K3 : List (ℕ×ℕ) := [(14032,2088),(14168,2103),(14312,2123),(14460,2146),(14544,2160),(14596,2168),(14640,2171),(14736,2185),(14772,2188),(14848,2199),(14852,2201),(14944,2217),(15052,2231),(15060,2232),(15104,2238),(15192,2246),(15276,2259),(15340,2268),(15428,2278),(15456,2281),(15576,2297),(15680,2310),(15720,2316),(15756,2321),(15824,2332),(15852,2337),(15884,2341),(15948,2352),(16020,2357),(16028,2358),(16040,2361),(16148,2375),(16252,2391),(16380,2405),(16516,2425),(16652,2445)]
theorem paidJ80K3 : PrimeHeightJob row job80 (job80.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K3 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K3.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K3
def capsJ80K4 : List (ℕ×ℕ) := [(13248,1981),(13312,1986),(13360,1995),(13408,2003),(13480,2010),(13560,2021),(13652,2033),(13740,2047),(13844,2060),(13960,2076),(14076,2092),(14212,2110),(14284,2119),(14320,2124),(14340,2128),(14364,2130),(14368,2132),(14404,2137),(14432,2142),(14460,2146),(14476,2150),(14496,2153),(14508,2154),(14520,2156),(14540,2159),(14564,2162),(14584,2166),(14604,2169),(14644,2172),(14672,2174),(14688,2178),(14732,2184),(14784,2190),(14840,2198),(14848,2199),(14884,2207),(14924,2213),(14948,2218),(15000,2223),(15012,2226),(15028,2228),(15052,2231),(15108,2238),(15192,2246),(15276,2259),(15384,2272),(15516,2288),(15664,2307),(15796,2329),(15932,2349),(16060,2366),(16216,2386)]
theorem paidJ80K4 : PrimeHeightJob row job80 (job80.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K4
def capsJ80K5 : List (ℕ×ℕ) := [(13176,1971),(13200,1975),(13236,1979),(13292,1983),(13352,1993),(13400,2001),(13476,2009),(13552,2020),(13648,2032),(13736,2046),(13836,2059),(13948,2073),(14068,2091),(14196,2108),(14204,2109),(14220,2111),(14228,2113),(14240,2115),(14252,2117),(14284,2119),(14320,2124),(14340,2128),(14368,2132),(14404,2137),(14432,2142),(14460,2146),(14476,2150),(14496,2153),(14520,2156),(14540,2159),(14564,2162),(14584,2166),(14604,2169),(14644,2172),(14688,2178),(14732,2184),(14784,2190),(14840,2198),(14884,2207),(14924,2213),(14948,2218),(15000,2223),(15052,2231),(15108,2238),(15192,2246),(15276,2259),(15384,2272)]
theorem paidJ80K5 : PrimeHeightJob row job80 (job80.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ80K5 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ80K5.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job80 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ80K5
def capsJ81K0 : List (ℕ×ℕ) := [(12624,1895),(12708,1906),(12816,1919),(12936,1934),(13064,1953),(13092,1958),(13152,1966),(13180,1972),(13232,1978),(13324,1988),(13400,2001),(13484,2011),(13508,2015),(13592,2026),(13640,2031),(13668,2036),(13684,2038),(13748,2049),(13760,2051),(13836,2059),(13900,2068),(13944,2072),(14032,2088),(14052,2090),(14080,2094),(14112,2098),(14128,2101),(14180,2105),(14228,2113),(14248,2116),(14308,2122),(14376,2133),(14440,2143),(14476,2150),(14536,2158),(14596,2168),(14676,2175),(14736,2185),(14772,2188),(14860,2203),(14940,2216),(15028,2228),(15120,2240),(15216,2251),(15300,2262)]
theorem paidJ81K0 : PrimeHeightJob row job81 (job81.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K0
def capsJ81K1 : List (ℕ×ℕ) := [(12300,1848),(12364,1859),(12448,1868),(12516,1880),(12604,1890),(12700,1905),(12748,1910),(12812,1918),(12816,1919),(12888,1928),(12944,1936),(13024,1948),(13032,1950),(13112,1960),(13184,1973),(13200,1975),(13232,1978),(13288,1982),(13344,1991),(13384,2000),(13440,2005),(13500,2014),(13536,2017),(13584,2023),(13668,2036),(13696,2042),(13712,2044),(13740,2047),(13744,2048),(13748,2049),(13776,2052),(13816,2056),(13844,2060),(13860,2061),(13908,2069),(13956,2075),(13960,2076),(14016,2084),(14076,2092),(14128,2101),(14196,2108),(14288,2119),(14376,2133),(14440,2143),(14508,2154),(14580,2165),(14596,2168)]
theorem paidJ81K1 : PrimeHeightJob row job81 (job81.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K1
def capsJ81K2 : List (ℕ×ℕ) := [(12000,1806),(12088,1819),(12200,1832),(12300,1848),(12396,1862),(12436,1867),(12492,1876),(12560,1885),(12616,1893),(12628,1896),(12696,1904),(12708,1906),(12812,1918),(12900,1929),(12936,1934),(12944,1936),(13012,1946),(13044,1952),(13080,1955),(13152,1966),(13184,1973),(13216,1977),(13308,1985),(13360,1995),(13384,2000),(13400,2001),(13440,2005),(13484,2011),(13540,2018),(13604,2027),(13668,2036),(13712,2044),(13736,2046),(13808,2055),(13872,2064),(13956,2075),(14032,2088),(14112,2098),(14220,2111)]
theorem paidJ81K2 : PrimeHeightJob row job81 (job81.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K2 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K2.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K2
def capsJ81K3 : List (ℕ×ℕ) := [(11340,1716),(11376,1722),(11416,1727),(11452,1733),(11504,1739),(11556,1746),(11604,1754),(11652,1762),(11716,1769),(11764,1779),(11820,1784),(11920,1794),(12048,1810),(12188,1829),(12224,1835),(12264,1841),(12296,1847),(12324,1850),(12348,1855),(12364,1859),(12396,1862),(12432,1866),(12460,1871),(12472,1872),(12504,1878),(12528,1883),(12564,1886),(12612,1892),(12668,1899),(12740,1907),(12772,1914),(12812,1918),(12852,1924),(12900,1929),(12964,1942),(13044,1952),(13144,1964),(13236,1979),(13352,1993),(13480,2010),(13624,2030),(13768,2051),(13844,2060)]
theorem paidJ81K3 : PrimeHeightJob row job81 (job81.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K3
def capsJ81K4 : List (ℕ×ℕ) := [(11136,1690),(11200,1698),(11260,1706),(11328,1715),(11416,1727),(11508,1740),(11556,1746),(11600,1753),(11648,1761),(11708,1768),(11740,1775),(11760,1777),(11820,1784),(11920,1794),(12000,1806),(12048,1810),(12056,1813),(12112,1823),(12184,1828),(12196,1831),(12268,1842),(12348,1855),(12436,1867),(12464,1871),(12492,1876),(12516,1880),(12560,1885),(12608,1891),(12612,1892),(12660,1897),(12708,1906),(12760,1912),(12824,1921),(12908,1931),(12992,1944),(13080,1955),(13128,1962)]
theorem paidJ81K4 : PrimeHeightJob row job81 (job81.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ81K4 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ81K4.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job81 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ81K4
def capsJ82K0 : List (ℕ×ℕ) := [(10776,1638),(10848,1649),(10932,1660),(11044,1673),(11136,1690),(11200,1698),(11244,1704),(11260,1706),(11340,1716),(11424,1728),(11452,1733),(11512,1741),(11596,1753),(11640,1759),(11688,1764),(11728,1772),(11768,1780),(11820,1784),(11900,1791),(11980,1804),(12000,1806),(12056,1813),(12104,1821),(12108,1822),(12192,1830),(12208,1833),(12268,1842),(12324,1850),(12340,1854),(12416,1865),(12420,1865),(12500,1877),(12600,1889),(12696,1904),(12816,1919),(12868,1927)]
theorem paidJ82K0 : PrimeHeightJob row job82 (job82.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K0 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K0.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K0
def capsJ82K1 : List (ℕ×ℕ) := [(10568,1604),(10680,1621),(10776,1638),(10884,1652),(10912,1658),(10980,1666),(11000,1669),(11052,1674),(11116,1687),(11160,1693),(11196,1697),(11288,1710),(11300,1712),(11360,1719),(11380,1723),(11424,1728),(11476,1737),(11556,1746),(11564,1747),(11632,1758),(11720,1770),(11744,1776),(11764,1779),(11792,1782),(11812,1783),(11844,1787),(11920,1794),(11924,1795),(12000,1806),(12084,1818),(12196,1831),(12296,1847),(12396,1862),(12456,1870)]
theorem paidJ82K1 : PrimeHeightJob row job82 (job82.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K1
def capsJ82K2 : List (ℕ×ℕ) := [(10272,1565),(10356,1576),(10432,1588),(10532,1601),(10628,1614),(10700,1625),(10740,1632),(10764,1635),(10836,1645),(10848,1649),(10860,1651),(10884,1652),(10964,1663),(11008,1670),(11060,1676),(11100,1684),(11136,1690),(11188,1696),(11232,1702),(11288,1710),(11340,1716),(11392,1724),(11416,1727),(11424,1728),(11440,1732),(11452,1733),(11464,1736),(11484,1738),(11512,1741),(11556,1746),(11584,1752),(11620,1757),(11640,1759),(11676,1762),(11688,1764),(11720,1770),(11760,1777),(11812,1783),(11900,1791),(11980,1804),(12080,1817),(12184,1828)]
theorem paidJ82K2 : PrimeHeightJob row job82 (job82.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K2 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K2.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K2
end ClosedCusp.HighWheel.CommonWheel240At12

namespace ClosedCusp.HighWheel.CommonWheel240At12
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(80,2),(80,3),(80,4),(80,5),(81,0),(81,1),(81,2),(81,3),(81,4),(82,0),(82,1),(82,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job82=b := Option.some.inj jb
  subst b
  change job82.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ82K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At12

namespace ClosedCusp.HighWheel.CommonWheel240At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ82K3 : List (ℕ×ℕ) := [(9756,1492),(9848,1505),(9952,1519),(10052,1535),(10080,1540),(10120,1548),(10176,1554),(10232,1561),(10248,1563),(10348,1574),(10368,1578),(10440,1589),(10456,1592),(10504,1597),(10548,1602),(10584,1607),(10672,1619),(10732,1631),(10780,1639),(10836,1645),(10844,1648),(10860,1651),(10892,1654),(10900,1656),(10928,1659),(10972,1665),(11020,1671),(11072,1679),(11104,1685),(11116,1687),(11136,1690),(11188,1696),(11200,1698),(11244,1704),(11296,1711),(11372,1721),(11400,1725),(11440,1732),(11524,1742),(11608,1755),(11708,1768),(11812,1783)]
theorem paidJ82K3 : PrimeHeightJob row job82 (job82.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K3 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K3.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K3
def capsJ82K4 : List (ℕ×ℕ) := [(9384,1444),(9420,1448),(9456,1454),(9508,1460),(9568,1468),(9640,1477),(9732,1488),(9756,1492),(9808,1500),(9816,1502),(9880,1508),(9932,1515),(9952,1519),(10000,1530),(10016,1533),(10048,1535),(10056,1536),(10080,1540),(10092,1543),(10104,1545),(10108,1546),(10112,1547),(10120,1548),(10132,1549),(10152,1551),(10176,1554),(10216,1558),(10252,1564),(10296,1568),(10356,1576),(10416,1584),(10420,1585),(10448,1591),(10460,1593),(10476,1595),(10500,1597),(10532,1601),(10568,1604),(10576,1606),(10616,1612),(10664,1618),(10708,1626),(10748,1633),(10776,1638),(10800,1640),(10820,1642),(10852,1650),(10892,1654),(10936,1661),(10980,1666),(11052,1674),(11104,1685),(11160,1693),(11200,1698)]
theorem paidJ82K4 : PrimeHeightJob row job82 (job82.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K4
def capsJ83K0 : List (ℕ×ℕ) := [(9244,1423),(9300,1432),(9364,1441),(9436,1451),(9524,1462),(9588,1470),(9636,1476),(9664,1479),(9708,1485),(9744,1490),(9820,1503),(9932,1515),(9948,1518),(9988,1529),(10012,1532),(10052,1535),(10068,1539),(10104,1545),(10168,1553),(10236,1562),(10296,1568),(10340,1573),(10356,1576),(10420,1585),(10440,1589),(10464,1594),(10532,1601),(10616,1612),(10700,1625),(10776,1638),(10828,1644)]
theorem paidJ83K0 : PrimeHeightJob row job83 (job83.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K0
def capsJ83K1 : List (ℕ×ℕ) := [(8980,1388),(9000,1392),(9036,1396),(9084,1402),(9124,1407),(9168,1415),(9240,1421),(9308,1433),(9320,1434),(9352,1440),(9384,1444),(9404,1445),(9452,1453),(9480,1456),(9508,1460),(9528,1463),(9580,1469),(9684,1480),(9744,1490),(9780,1496),(9796,1499),(9868,1507),(9880,1508),(9948,1518),(9988,1529),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10064,1538),(10080,1540),(10100,1544),(10112,1547),(10120,1548),(10132,1549),(10152,1551),(10176,1554),(10192,1557),(10220,1559),(10248,1563),(10276,1566),(10348,1574),(10420,1585),(10480,1596),(10576,1606),(10624,1613)]
theorem paidJ83K1 : PrimeHeightJob row job83 (job83.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K1
def capsJ83K2 : List (ℕ×ℕ) := [(8792,1356),(8856,1367),(8916,1377),(8948,1381),(8964,1384),(8980,1388),(9000,1392),(9036,1396),(9064,1399),(9072,1400),(9076,1401),(9092,1404),(9120,1406),(9124,1407),(9128,1408),(9144,1411),(9168,1415),(9196,1416),(9216,1419),(9240,1421),(9256,1425),(9288,1430),(9308,1433),(9320,1434),(9352,1440),(9364,1441),(9404,1445),(9424,1449),(9432,1450),(9452,1453),(9484,1457),(9508,1460),(9520,1461),(9568,1468),(9600,1472),(9608,1474),(9636,1476),(9640,1477),(9688,1481),(9700,1483),(9756,1492),(9792,1498),(9808,1500),(9812,1501),(9820,1503),(9868,1507),(9888,1509),(9932,1515),(9960,1521),(9972,1525),(9984,1528),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10092,1543),(10100,1544),(10112,1547),(10132,1549),(10152,1551),(10168,1553),(10176,1554),(10220,1559),(10276,1566),(10348,1574)]
theorem paidJ83K2 : PrimeHeightJob row job83 (job83.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K2
def capsJ83K3 : List (ℕ×ℕ) := [(8324,1292),(8384,1300),(8452,1310),(8480,1313),(8532,1321),(8536,1322),(8616,1331),(8620,1332),(8692,1342),(8700,1343),(8724,1347),(8760,1353),(8820,1360),(8828,1363),(8852,1366),(8868,1370),(8896,1372),(8904,1374),(8912,1376),(8932,1379),(8948,1381),(8964,1384),(8984,1389),(9000,1392),(9032,1395),(9052,1397),(9072,1400),(9088,1403),(9120,1406),(9144,1411),(9160,1413),(9196,1416),(9204,1417),(9212,1418),(9224,1420),(9244,1423),(9264,1427),(9288,1430),(9320,1434),(9332,1437),(9336,1438),(9352,1440),(9372,1443),(9404,1445),(9408,1446),(9424,1449),(9440,1452),(9456,1454),(9484,1457),(9492,1458),(9520,1461),(9532,1464),(9552,1466),(9592,1471),(9636,1476),(9644,1478),(9688,1481),(9716,1486),(9732,1488),(9768,1494),(9784,1497),(9868,1507),(9880,1508),(9900,1511),(9952,1519),(10016,1533),(10080,1540)]
theorem paidJ83K3 : PrimeHeightJob row job83 (job83.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K3 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K3.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K3
def capsJ83K4 : List (ℕ×ℕ) := [(7984,1242),(8040,1251),(8052,1254),(8100,1261),(8116,1263),(8132,1266),(8176,1271),(8196,1275),(8224,1279),(8232,1280),(8240,1282),(8248,1283),(8272,1287),(8300,1289),(8324,1292),(8368,1298),(8384,1300),(8400,1302),(8404,1304),(8412,1306),(8448,1309),(8452,1310),(8480,1313),(8496,1316),(8512,1318),(8516,1319),(8540,1323),(8560,1325),(8592,1327),(8600,1328),(8620,1332),(8664,1337),(8668,1338),(8700,1343),(8744,1350),(8760,1353),(8800,1358),(8816,1360),(8824,1362),(8828,1363),(8832,1364),(8852,1366),(8896,1372),(8904,1374),(8912,1376),(8948,1381),(8964,1384),(8976,1387),(8984,1389),(8992,1391),(9000,1392),(9032,1395),(9052,1397),(9072,1400),(9088,1403),(9100,1405),(9120,1406),(9124,1407),(9132,1409),(9144,1411),(9156,1412),(9160,1413),(9196,1416),(9212,1418),(9224,1420),(9240,1421),(9244,1423),(9264,1427),(9288,1430),(9308,1433),(9332,1437),(9336,1438),(9352,1440),(9404,1445),(9408,1446),(9424,1449),(9480,1456),(9484,1457),(9580,1469)]
theorem paidJ83K4 : PrimeHeightJob row job83 (job83.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K4 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K4.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K4
def capsJ84K1 : List (ℕ×ℕ) := [(7704,1202),(7776,1211),(7856,1223),(7920,1232),(7940,1235),(7972,1241),(8012,1246),(8020,1247),(8040,1251),(8072,1256),(8104,1262),(8120,1264),(8132,1266),(8148,1269),(8176,1271),(8184,1272),(8220,1278),(8240,1282),(8260,1285),(8272,1287),(8300,1289),(8304,1290),(8320,1291),(8332,1294),(8380,1299),(8384,1300),(8400,1302),(8416,1307),(8444,1308),(8448,1309),(8476,1312),(8492,1315),(8536,1322),(8572,1326),(8600,1328),(8616,1331),(8668,1338),(8704,1344),(8720,1346),(8724,1347),(8744,1350),(8760,1353),(8764,1355),(8800,1358),(8820,1360),(8832,1364),(8860,1368),(8868,1370),(8900,1373),(8908,1375),(8932,1379),(8964,1384),(8984,1389),(9000,1392),(9032,1395),(9072,1400)]
theorem paidJ84K1 : PrimeHeightJob row job84 (job84.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K1
def capsJ84K2 : List (ℕ×ℕ) := [(7512,1176),(7592,1184),(7596,1185),(7648,1193),(7660,1196),(7704,1202),(7712,1204),(7720,1206),(7728,1207),(7776,1211),(7780,1213),(7800,1215),(7840,1221),(7856,1223),(7872,1226),(7896,1229),(7908,1231),(7920,1232),(7940,1235),(7960,1239),(7968,1240),(7972,1241),(7996,1245),(8024,1249),(8040,1251),(8072,1256),(8076,1257),(8080,1259),(8100,1261),(8116,1263),(8120,1264),(8124,1265),(8132,1266),(8140,1267),(8152,1269),(8172,1270),(8176,1271),(8196,1275),(8220,1278),(8224,1279),(8236,1281),(8248,1283),(8256,1284),(8260,1285),(8272,1287),(8300,1289),(8304,1290),(8320,1291),(8328,1293),(8336,1295),(8340,1296),(8344,1297),(8380,1299),(8384,1300),(8400,1302),(8404,1304),(8412,1306),(8416,1307),(8444,1308),(8448,1309),(8452,1310),(8476,1312),(8480,1313),(8488,1314),(8496,1316),(8500,1317),(8512,1318),(8520,1319),(8528,1320),(8532,1321),(8536,1322),(8540,1323),(8544,1324),(8564,1326),(8600,1328),(8608,1329),(8640,1335),(8664,1337),(8672,1339),(8688,1341),(8712,1345),(8720,1346),(8752,1352),(8800,1358),(8832,1364)]
theorem paidJ84K2 : PrimeHeightJob row job84 (job84.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K2 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K2.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K2
def capsJ84K3 : List (ℕ×ℕ) := [(7124,1123),(7168,1129),(7208,1136),(7240,1140),(7260,1142),(7268,1145),(7312,1150),(7320,1151),(7348,1157),(7364,1160),(7392,1161),(7460,1167),(7468,1169),(7512,1176),(7516,1177),(7572,1181),(7576,1182),(7580,1183),(7596,1185),(7600,1186),(7652,1194),(7656,1195),(7672,1198),(7692,1200),(7704,1202),(7764,1210),(7776,1211),(7780,1213),(7788,1214),(7836,1220),(7844,1222),(7864,1225),(7872,1226),(7896,1229),(7920,1232),(7960,1239),(7964,1240),(7992,1244),(8012,1246),(8020,1247),(8040,1251),(8072,1256),(8076,1257),(8100,1261),(8120,1264),(8124,1265),(8140,1267),(8152,1269),(8176,1271),(8192,1274),(8208,1277),(8232,1280),(8268,1286),(8272,1287),(8300,1289),(8324,1292),(8380,1299),(8384,1300),(8448,1309),(8528,1320),(8600,1328)]
theorem paidJ84K3 : PrimeHeightJob row job84 (job84.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K3 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K3.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K3
def capsJ84K4 : List (ℕ×ℕ) := [(6772,1069),(6812,1076),(6872,1083),(6928,1092),(6984,1101),(6988,1102),(7012,1106),(7044,1110),(7080,1115),(7108,1120),(7112,1121),(7148,1126),(7180,1130),(7188,1131),(7228,1137),(7232,1138),(7236,1139),(7256,1141),(7264,1143),(7268,1145),(7284,1146),(7300,1148),(7312,1150),(7320,1151),(7332,1154),(7340,1156),(7348,1157),(7352,1158),(7360,1159),(7364,1160),(7392,1161),(7404,1163),(7416,1165),(7468,1169),(7492,1172),(7500,1173),(7516,1177),(7532,1180),(7576,1182),(7596,1185),(7608,1188),(7620,1189),(7660,1196),(7668,1197),(7704,1202),(7760,1209),(7828,1218),(7856,1223),(7880,1227),(7896,1229),(7968,1240),(8040,1251),(8104,1262),(8172,1270)]
theorem paidJ84K4 : PrimeHeightJob row job84 (job84.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K4 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K4.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K4
def capsJ84K5 : List (ℕ×ℕ) := [(6724,1061),(6780,1070),(6820,1077),(6844,1079),(6876,1084),(6936,1093),(6972,1098),(6980,1100),(7024,1107),(7056,1111),(7076,1114),(7088,1117),(7116,1122),(7148,1126),(7168,1129),(7188,1131),(7192,1132),(7204,1135),(7232,1138),(7260,1142),(7284,1146),(7288,1147),(7300,1148),(7320,1151),(7332,1154),(7340,1156),(7348,1157),(7352,1158),(7360,1159),(7364,1160),(7392,1161),(7412,1164),(7428,1166),(7464,1168),(7476,1170),(7500,1173),(7532,1180),(7572,1181),(7596,1185),(7604,1187),(7620,1189),(7660,1196),(7704,1202),(7736,1209)]
theorem paidJ84K5 : PrimeHeightJob row job84 (job84.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K5 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K5.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K5
end ClosedCusp.HighWheel.CommonWheel240At24

namespace ClosedCusp.HighWheel.CommonWheel240At24
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(82,3),(82,4),(83,0),(83,1),(83,2),(83,3),(83,4),(84,1),(84,2),(84,3),(84,4),(84,5)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K3
  rcases hp with rfl | hp
  · have e : job82=b := Option.some.inj jb
    subst b
    change job82.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ82K4
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K0
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K1
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K2
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K3
  rcases hp with rfl | hp
  · have e : job83=b := Option.some.inj jb
    subst b
    change job83.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ83K4
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K1
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K2
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K3
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K4
  subst pair
  have e : job84=b := Option.some.inj jb
  subst b
  change job84.block.steps[5]?=some s at st
  simpa only [st,Option.getD_some] using paidJ84K5
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At24

namespace ClosedCusp.HighWheel.CommonWheel240At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ85K3 : List (ℕ×ℕ) := [(5808,927),(5856,935),(5896,941),(5916,943),(5956,948),(5992,953),(6000,955),(6008,957),(6036,962),(6048,965),(6060,967),(6096,970),(6100,972),(6112,974),(6128,976),(6140,978),(6160,981),(6180,983),(6192,985),(6204,986),(6208,987),(6220,989),(6248,992),(6256,993),(6276,997),(6280,998),(6284,999),(6300,1001),(6312,1003),(6316,1004),(6348,1007),(6352,1008),(6384,1012),(6408,1015),(6416,1017),(6420,1018),(6440,1021),(6452,1023),(6468,1024),(6472,1025),(6480,1026),(6500,1029),(6512,1030),(6520,1033),(6540,1034),(6552,1036),(6556,1037),(6568,1041),(6580,1043),(6588,1045),(6604,1046),(6612,1047),(6624,1048),(6628,1049),(6636,1050),(6644,1052),(6652,1054),(6668,1055),(6688,1058),(6692,1059),(6724,1061),(6736,1063),(6760,1068),(6788,1072),(6792,1073),(6832,1078),(6844,1079),(6872,1083),(6916,1091),(6960,1097)]
theorem paidJ85K3 : PrimeHeightJob row job85 (job85.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K3 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ85K3.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K3
def capsJ85K4 : List (ℕ×ℕ) := [(5670,897),(5732,908),(5796,918),(5836,924),(5912,935),(6002,947),(6060,956),(6102,963),(6167,969),(6172,969),(6250,980),(6330,993),(6414,1005),(6492,1019),(6570,1031),(6653,1044)]
theorem paidJ85K4 : PrimeHeightJob row job85 (job85.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ85K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K4
def capsJ86K0 : List (ℕ×ℕ) := [(5678,898),(5732,908),(5790,917),(5868,927),(5958,940),(6020,950),(6026,952),(6054,955),(6098,962),(6172,969),(6250,980),(6316,992),(6402,1003),(6454,1012)]
theorem paidJ86K0 : PrimeHeightJob row job86 (job86.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K0
def capsJ86K1 : List (ℕ×ℕ) := [(5503,877),(5574,884),(5664,896),(5738,910),(5802,920),(5888,932),(5948,938),(5976,944),(6006,948),(6060,956),(6136,966),(6230,978),(6330,993),(6436,1008)]
theorem paidJ86K1 : PrimeHeightJob row job86 (job86.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K1 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K1
def capsJ86K2 : List (ℕ×ℕ) := [(5238,838),(5286,846),(5348,855),(5424,865),(5524,877),(5616,889),(5640,893),(5682,899),(5732,908),(5756,912),(5790,917),(5880,929),(5964,941),(6049,954),(6172,969),(6282,987)]
theorem paidJ86K2 : PrimeHeightJob row job86 (job86.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K2
def capsJ86K3 : List (ℕ×ℕ) := [(4960,799),(5010,806),(5068,814),(5130,823),(5192,833),(5258,840),(5292,847),(5328,853),(5344,854),(5364,857),(5420,864),(5432,867),(5468,872),(5556,881),(5652,895),(5730,907),(5769,917),(5880,929),(5944,937)]
theorem paidJ86K3 : PrimeHeightJob row job86 (job86.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K3
def capsJ86K4 : List (ℕ×ℕ) := [(4838,780),(4890,786),(4946,795),(4996,804),(5056,812),(5126,822),(5150,827),(5184,830),(5192,833),(5222,835),(5266,842),(5300,849),(5348,855),(5396,862),(5462,870),(5556,881),(5652,895)]
theorem paidJ86K4 : PrimeHeightJob row job86 (job86.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K4
def capsJ86K5 : List (ℕ×ℕ) := [(4776,771),(4806,777),(4842,781),(4878,785),(4928,793),(4974,801),(5032,809),(5102,818),(5130,823),(5136,824),(5153,828),(5184,830),(5228,836),(5268,843),(5310,850),(5348,855),(5396,862),(5462,870),(5496,875)]
theorem paidJ86K5 : PrimeHeightJob row job86 (job86.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K5 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ86K5.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K5
def capsJ87K0 : List (ℕ×ℕ) := [(4714,760),(4740,766),(4776,771),(4806,777),(4846,782),(4899,789),(4958,798),(5012,807),(5032,809),(5064,813),(5072,815),(5102,818),(5136,824),(5180,829),(5228,836),(5280,844),(5328,853),(5370,860),(5426,866)]
theorem paidJ87K0 : PrimeHeightJob row job87 (job87.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K0
def capsJ87K1 : List (ℕ×ℕ) := [(4482,727),(4536,734),(4604,742),(4632,747),(4670,755),(4686,756),(4734,765),(4762,770),(4790,773),(4802,776),(4806,777),(4838,780),(4842,781),(4878,785),(4925,793),(4956,797),(4970,800),(4984,803),(5004,805),(5026,808),(5032,809),(5072,815),(5090,817),(5102,818),(5130,823),(5180,829),(5250,839),(5296,848),(5364,857)]
theorem paidJ87K1 : PrimeHeightJob row job87 (job87.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K1 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K1
def capsJ87K2 : List (ℕ×ℕ) := [(4254,692),(4308,697),(4366,708),(4427,717),(4482,727),(4512,733),(4542,735),(4548,736),(4580,740),(4628,746),(4656,754),(4712,759),(4714,760),(4746,768),(4790,773),(4838,780),(4896,788),(4958,798),(5026,808),(5068,814)]
theorem paidJ87K2 : PrimeHeightJob row job87 (job87.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K2 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K2
def capsJ87K3 : List (ℕ×ℕ) := [(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4412,715),(4427,717),(4436,720),(4451,724),(4470,726),(4494,728),(4500,730),(4512,733),(4548,736),(4606,742),(4643,750),(4690,757),(4734,765),(4776,771),(4822,779)]
theorem paidJ87K3 : PrimeHeightJob row job87 (job87.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K3
end ClosedCusp.HighWheel.CommonWheel240At36

namespace ClosedCusp.HighWheel.CommonWheel240At36
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(85,3),(85,4),(86,0),(86,1),(86,2),(86,3),(86,4),(86,5),(87,0),(87,1),(87,2),(87,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job87=b := Option.some.inj jb
  subst b
  change job87.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ87K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At36

namespace ClosedCusp.HighWheel.CommonWheel240At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ87K4 : List (ℕ×ℕ) := [(4016,656),(4026,658),(4036,660),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4686,756)]
theorem paidJ87K4 : PrimeHeightJob row job87 (job87.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ87K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K4
def capsJ88K0 : List (ℕ×ℕ) := [(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4566,738)]
theorem paidJ88K0 : PrimeHeightJob row job88 (job88.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K0
def capsJ88K1 : List (ℕ×ℕ) := [(3812,625),(3840,628),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4566,738)]
theorem paidJ88K1 : PrimeHeightJob row job88 (job88.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K1
def capsJ88K2 : List (ℕ×ℕ) := [(3632,598),(3666,603),(3704,609),(3750,615),(3796,623),(3862,630),(3882,633),(3916,639),(3924,641),(3960,645),(3995,652),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4208,685),(4254,692),(4326,700)]
theorem paidJ88K2 : PrimeHeightJob row job88 (job88.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K2
def capsJ88K3 : List (ℕ×ℕ) := [(3526,583),(3542,585),(3572,590),(3618,595),(3660,602),(3700,608),(3752,616),(3780,618),(3804,624),(3834,627),(3871,631),(3878,632),(3912,638),(3946,644),(3995,652),(4036,660),(4070,666),(4104,670)]
theorem paidJ88K3 : PrimeHeightJob row job88 (job88.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K3
def capsJ88K4 : List (ℕ×ℕ) := [(3444,571),(3458,574),(3504,577),(3542,585),(3576,591),(3618,595),(3668,604),(3684,607),(3700,608),(3716,612),(3750,615),(3788,621),(3834,627),(3878,632),(3924,641),(3972,649),(3995,652)]
theorem paidJ88K4 : PrimeHeightJob row job88 (job88.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K4
def capsJ88K5 : List (ℕ×ℕ) := [(3400,565),(3428,569),(3458,574),(3512,579),(3552,587),(3618,595),(3632,598),(3648,600),(3666,603),(3704,609),(3750,615),(3796,623),(3862,630),(3894,635)]
theorem paidJ88K5 : PrimeHeightJob row job88 (job88.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ88K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K5
def capsJ89K0 : List (ℕ×ℕ) := [(3282,546),(3324,551),(3354,559),(3376,562),(3394,564),(3410,566),(3444,571),(3489,576),(3504,577),(3510,578),(3542,585),(3552,587),(3576,591),(3601,594),(3612,594),(3630,597),(3648,600),(3680,606),(3716,612),(3735,613),(3780,618),(3840,628)]
theorem paidJ89K0 : PrimeHeightJob row job89 (job89.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K0
def capsJ89K1 : List (ℕ×ℕ) := [(3126,519),(3152,526),(3180,531),(3210,535),(3240,540),(3278,545),(3290,548),(3312,549),(3332,552),(3334,553),(3347,556),(3354,559),(3360,560),(3372,561),(3390,563),(3410,566),(3422,568),(3428,569),(3444,571),(3462,575),(3510,578),(3546,586),(3578,592),(3630,597),(3680,606),(3700,608)]
theorem paidJ89K1 : PrimeHeightJob row job89 (job89.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K1
def capsJ89K2 : List (ℕ×ℕ) := [(3034,506),(3072,511),(3116,518),(3150,524),(3180,531),(3210,535),(3216,537),(3222,538),(3236,539),(3246,541),(3260,542),(3278,545),(3282,546),(3290,548),(3320,550),(3337,555),(3348,558),(3360,560),(3376,562),(3394,564),(3416,567),(3444,571),(3500,576),(3504,577)]
theorem paidJ89K2 : PrimeHeightJob row job89 (job89.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K2
def capsJ89K3 : List (ℕ×ℕ) := [(2948,492),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3162,529),(3180,531),(3204,534),(3216,537),(3240,540),(3276,544),(3320,550),(3348,558),(3376,562),(3410,566)]
theorem paidJ89K3 : PrimeHeightJob row job89 (job89.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K3
def capsJ89K4 : List (ℕ×ℕ) := [(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3324,551)]
theorem paidJ89K4 : PrimeHeightJob row job89 (job89.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K4
end ClosedCusp.HighWheel.CommonWheel240At48

namespace ClosedCusp.HighWheel.CommonWheel240At48
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(87,4),(88,0),(88,1),(88,2),(88,3),(88,4),(88,5),(89,0),(89,1),(89,2),(89,3),(89,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job89=b := Option.some.inj jb
  subst b
  change job89.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ89K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At48

namespace ClosedCusp.HighWheel.CommonWheel240At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ89K5 : List (ℕ×ℕ) := [(2674,452),(2712,458),(2762,465),(2816,473),(2838,477),(2880,482),(2934,489),(2952,493),(2960,494),(2986,498),(3048,507),(3116,518),(3150,524)]
theorem paidJ89K5 : PrimeHeightJob row job89 (job89.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K5
def capsJ89K6 : List (ℕ×ℕ) := [(2586,437),(2598,440),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(2990,499)]
theorem paidJ89K6 : PrimeHeightJob row job89 (job89.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K6 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K6.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K6
def capsJ89K7 : List (ℕ×ℕ) := [(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2910,486)]
theorem paidJ89K7 : PrimeHeightJob row job89 (job89.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K7 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K7.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K7
def capsJ89K8 : List (ℕ×ℕ) := [(2440,411),(2466,417),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2838,477)]
theorem paidJ89K8 : PrimeHeightJob row job89 (job89.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K8 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K8.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K8
def capsJ90K0 : List (ℕ×ℕ) := [(2390,406),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2719,460)]
theorem paidJ90K0 : PrimeHeightJob row job90 (job90.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K0
def capsJ90K1 : List (ℕ×ℕ) := [(2274,387),(2296,390),(2322,394),(2342,398),(2370,402),(2390,406),(2436,410),(2476,418),(2496,425),(2526,428),(2556,433),(2590,438),(2618,444),(2646,449),(2686,454),(2690,455)]
theorem paidJ90K1 : PrimeHeightJob row job90 (job90.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K1
def capsJ90K2 : List (ℕ×ℕ) := [(2226,381),(2256,385),(2312,392),(2366,401),(2370,402),(2410,408),(2456,415),(2490,423),(2528,429),(2552,432)]
theorem paidJ90K2 : PrimeHeightJob row job90 (job90.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K2
def capsJ90K3 : List (ℕ×ℕ) := [(2168,372),(2190,376),(2220,380),(2256,385),(2312,392),(2342,398),(2376,403),(2430,409),(2476,418),(2483,420)]
theorem paidJ90K3 : PrimeHeightJob row job90 (job90.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K3
def capsJ90K4 : List (ℕ×ℕ) := [(2050,356),(2072,359),(2102,363),(2120,365),(2136,368),(2148,369),(2178,374),(2186,375),(2202,379),(2212,380),(2235,382),(2252,384),(2256,385),(2284,388),(2296,390),(2326,395),(2336,397),(2352,399),(2380,404),(2425,409)]
theorem paidJ90K4 : PrimeHeightJob row job90 (job90.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K4
def capsJ90K5 : List (ℕ×ℕ) := [(2036,355),(2050,356),(2072,359),(2097,362),(2116,364),(2148,369),(2160,371),(2178,374),(2198,378),(2226,381),(2246,383),(2284,388),(2296,390)]
theorem paidJ90K5 : PrimeHeightJob row job90 (job90.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K5
def capsJ93K3 : List (ℕ×ℕ) := [(1286,226),(1304,228),(1322,231),(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257),(1500,262),(1512,264)]
theorem paidJ93K3 : PrimeHeightJob row job93 (job93.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K3
def capsJ93K4 : List (ℕ×ℕ) := [(1232,217),(1248,219),(1266,222),(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1412,247),(1427,249)]
theorem paidJ93K4 : PrimeHeightJob row job93 (job93.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K4
end ClosedCusp.HighWheel.CommonWheel240At60

namespace ClosedCusp.HighWheel.CommonWheel240At60
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(89,5),(89,6),(89,7),(89,8),(90,0),(90,1),(90,2),(90,3),(90,4),(90,5),(93,3),(93,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K3
  subst pair
  have e : job93=b := Option.some.inj jb
  subst b
  change job93.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ93K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At60

namespace ClosedCusp.HighWheel.CommonWheel240At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ94K0 : List (ℕ×ℕ) := [(1230,216),(1248,219),(1268,223),(1286,226),(1314,229),(1344,234),(1362,237)]
theorem paidJ94K0 : PrimeHeightJob row job94 (job94.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K0
def capsJ94K1 : List (ℕ×ℕ) := [(1194,210),(1212,213),(1230,216),(1248,219),(1268,223),(1286,226),(1314,229),(1344,234),(1362,237)]
theorem paidJ94K1 : PrimeHeightJob row job94 (job94.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K1
def capsJ94K2 : List (ℕ×ℕ) := [(1164,205),(1186,208),(1200,211),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1320,230)]
theorem paidJ94K2 : PrimeHeightJob row job94 (job94.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K2
def capsJ94K3 : List (ℕ×ℕ) := [(1098,194),(1110,196),(1122,198),(1130,200),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1284,225)]
theorem paidJ94K3 : PrimeHeightJob row job94 (job94.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K3
def capsJ94K4 : List (ℕ×ℕ) := [(1046,186),(1056,188),(1068,189),(1084,192),(1098,194),(1116,197),(1130,200),(1148,203),(1172,206),(1194,210),(1218,214)]
theorem paidJ94K4 : PrimeHeightJob row job94 (job94.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K4
def capsJ94K5 : List (ℕ×ℕ) := [(1036,185),(1046,186),(1056,188),(1070,190),(1084,192),(1106,195),(1124,199),(1136,202),(1152,204),(1164,205)]
theorem paidJ94K5 : PrimeHeightJob row job94 (job94.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K5
def capsJ95K0 : List (ℕ×ℕ) := [(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1148,203)]
theorem paidJ95K0 : PrimeHeightJob row job95 (job95.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K0
def capsJ95K1 : List (ℕ×ℕ) := [(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1124,199)]
theorem paidJ95K1 : PrimeHeightJob row job95 (job95.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K1
def capsJ95K2 : List (ℕ×ℕ) := [(952,170),(968,173),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1098,194)]
theorem paidJ95K2 : PrimeHeightJob row job95 (job95.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K2
def capsJ95K3 : List (ℕ×ℕ) := [(890,161),(900,162),(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1043,186)]
theorem paidJ95K3 : PrimeHeightJob row job95 (job95.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K3
def capsJ95K4 : List (ℕ×ℕ) := [(876,159),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176)]
theorem paidJ95K4 : PrimeHeightJob row job95 (job95.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K4
def capsJ96K0 : List (ℕ×ℕ) := [(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(966,172)]
theorem paidJ96K0 : PrimeHeightJob row job96 (job96.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K0
end ClosedCusp.HighWheel.CommonWheel240At72

namespace ClosedCusp.HighWheel.CommonWheel240At72
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(94,0),(94,1),(94,2),(94,3),(94,4),(94,5),(95,0),(95,1),(95,2),(95,3),(95,4),(96,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job96=b := Option.some.inj jb
  subst b
  change job96.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ96K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At72

namespace ClosedCusp.HighWheel.CommonWheel240At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ96K1 : List (ℕ×ℕ) := [(848,154),(852,155),(860,156),(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171)]
theorem paidJ96K1 : PrimeHeightJob row job96 (job96.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K1
def capsJ96K2 : List (ℕ×ℕ) := [(810,147),(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(930,166),(936,168)]
theorem paidJ96K2 : PrimeHeightJob row job96 (job96.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K2
def capsJ96K3 : List (ℕ×ℕ) := [(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160)]
theorem paidJ96K3 : PrimeHeightJob row job96 (job96.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K3
def capsJ96K4 : List (ℕ×ℕ) := [(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153)]
theorem paidJ96K4 : PrimeHeightJob row job96 (job96.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K4
def capsJ96K5 : List (ℕ×ℕ) := [(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150)]
theorem paidJ96K5 : PrimeHeightJob row job96 (job96.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K5
def capsJ97K0 : List (ℕ×ℕ) := [(726,133),(732,134),(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148)]
theorem paidJ97K0 : PrimeHeightJob row job97 (job97.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K0
def capsJ97K1 : List (ℕ×ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(770,141),(788,143),(800,145)]
theorem paidJ97K1 : PrimeHeightJob row job97 (job97.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K1
def capsJ97K2 : List (ℕ×ℕ) := [(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138)]
theorem paidJ97K2 : PrimeHeightJob row job97 (job97.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K2
def capsJ97K3 : List (ℕ×ℕ) := [(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(720,132)]
theorem paidJ97K3 : PrimeHeightJob row job97 (job97.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K3
def capsJ97K4 : List (ℕ×ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129)]
theorem paidJ97K4 : PrimeHeightJob row job97 (job97.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K4
def capsJ98K0 : List (ℕ×ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(684,127)]
theorem paidJ98K0 : PrimeHeightJob row job98 (job98.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K0
def capsJ98K1 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126)]
theorem paidJ98K1 : PrimeHeightJob row job98 (job98.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K1
end ClosedCusp.HighWheel.CommonWheel240At84

namespace ClosedCusp.HighWheel.CommonWheel240At84
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(96,1),(96,2),(96,3),(96,4),(96,5),(97,0),(97,1),(97,2),(97,3),(97,4),(98,0),(98,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job98=b := Option.some.inj jb
  subst b
  change job98.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ98K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At84

namespace ClosedCusp.HighWheel.CommonWheel240At96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ98K2 : List (ℕ×ℕ) := [(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(648,119)]
theorem paidJ98K2 : PrimeHeightJob row job98 (job98.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K2
def capsJ98K3 : List (ℕ×ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(612,114)]
theorem paidJ98K3 : PrimeHeightJob row job98 (job98.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K3
def capsJ98K4 : List (ℕ×ℕ) := [(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111)]
theorem paidJ98K4 : PrimeHeightJob row job98 (job98.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K4
def capsJ98K5 : List (ℕ×ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(583,109)]
theorem paidJ98K5 : PrimeHeightJob row job98 (job98.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K5
def capsJ99K0 : List (ℕ×ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108)]
theorem paidJ99K0 : PrimeHeightJob row job99 (job99.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K0
def capsJ99K1 : List (ℕ×ℕ) := [(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(552,103)]
theorem paidJ99K1 : PrimeHeightJob row job99 (job99.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K1
def capsJ99K2 : List (ℕ×ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(523,99)]
theorem paidJ99K2 : PrimeHeightJob row job99 (job99.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K2
def capsJ99K3 : List (ℕ×ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(510,96)]
theorem paidJ99K3 : PrimeHeightJob row job99 (job99.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K3
def capsJ99K4 : List (ℕ×ℕ) := [(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(496,94)]
theorem paidJ99K4 : PrimeHeightJob row job99 (job99.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K4
def capsJ100K0 : List (ℕ×ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(483,93)]
theorem paidJ100K0 : PrimeHeightJob row job100 (job100.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K0
def capsJ100K1 : List (ℕ×ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89)]
theorem paidJ100K1 : PrimeHeightJob row job100 (job100.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K1
def capsJ100K2 : List (ℕ×ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(446,85)]
theorem paidJ100K2 : PrimeHeightJob row job100 (job100.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K2
end ClosedCusp.HighWheel.CommonWheel240At96

namespace ClosedCusp.HighWheel.CommonWheel240At96
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(98,2),(98,3),(98,4),(98,5),(99,0),(99,1),(99,2),(99,3),(99,4),(100,0),(100,1),(100,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job100=b := Option.some.inj jb
  subst b
  change job100.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ100K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At96

namespace ClosedCusp.HighWheel.CommonWheel240At108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ100K3 : List (ℕ×ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(435,83)]
theorem paidJ100K3 : PrimeHeightJob row job100 (job100.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K3
def capsJ100K4 : List (ℕ×ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(426,81)]
theorem paidJ100K4 : PrimeHeightJob row job100 (job100.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K4
def capsJ101K0 : List (ℕ×ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ101K0 : PrimeHeightJob row job101 (job101.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K0
def capsJ101K1 : List (ℕ×ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ101K1 : PrimeHeightJob row job101 (job101.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K1
def capsJ101K2 : List (ℕ×ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(385,74)]
theorem paidJ101K2 : PrimeHeightJob row job101 (job101.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K2
def capsJ101K3 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71)]
theorem paidJ101K3 : PrimeHeightJob row job101 (job101.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K3
def capsJ101K4 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(362,69)]
theorem paidJ101K4 : PrimeHeightJob row job101 (job101.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K4
def capsJ101K5 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(342,66)]
theorem paidJ101K5 : PrimeHeightJob row job101 (job101.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K5
def capsJ102K0 : List (ℕ×ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(342,66)]
theorem paidJ102K0 : PrimeHeightJob row job102 (job102.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K0
def capsJ102K1 : List (ℕ×ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(329,64)]
theorem paidJ102K1 : PrimeHeightJob row job102 (job102.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K1
def capsJ102K2 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(317,62)]
theorem paidJ102K2 : PrimeHeightJob row job102 (job102.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K2
def capsJ102K3 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(300,59),(309,61)]
theorem paidJ102K3 : PrimeHeightJob row job102 (job102.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K3
end ClosedCusp.HighWheel.CommonWheel240At108

namespace ClosedCusp.HighWheel.CommonWheel240At108
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(100,3),(100,4),(101,0),(101,1),(101,2),(101,3),(101,4),(101,5),(102,0),(102,1),(102,2),(102,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job102=b := Option.some.inj jb
  subst b
  change job102.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ102K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At108

namespace ClosedCusp.HighWheel.CommonWheel240At120
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ102K4 : List (ℕ×ℕ) := [(270,54),(272,55),(278,56),(288,57),(294,58)]
theorem paidJ102K4 : PrimeHeightJob row job102 (job102.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K4
def capsJ103K0 : List (ℕ×ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57)]
theorem paidJ103K0 : PrimeHeightJob row job103 (job103.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K0
def capsJ103K1 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(277,56)]
theorem paidJ103K1 : PrimeHeightJob row job103 (job103.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K1
def capsJ103K2 : List (ℕ×ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(270,54)]
theorem paidJ103K2 : PrimeHeightJob row job103 (job103.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K2
def capsJ103K3 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(263,53)]
theorem paidJ103K3 : PrimeHeightJob row job103 (job103.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K3
def capsJ103K4 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51)]
theorem paidJ103K4 : PrimeHeightJob row job103 (job103.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K4
def capsJ104K0 : List (ℕ×ℕ) := [(218,46),(230,47),(242,49),(245,50)]
theorem paidJ104K0 : PrimeHeightJob row job104 (job104.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K0
def capsJ104K1 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47),(237,48)]
theorem paidJ104K1 : PrimeHeightJob row job104 (job104.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K1
def capsJ104K2 : List (ℕ×ℕ) := [(212,44),(216,45),(218,46),(230,47)]
theorem paidJ104K2 : PrimeHeightJob row job104 (job104.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K2
def capsJ104K3 : List (ℕ×ℕ) := [(200,42),(210,43),(216,45),(218,46),(224,47)]
theorem paidJ104K3 : PrimeHeightJob row job104 (job104.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K3
def capsJ104K4 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(210,43),(214,45)]
theorem paidJ104K4 : PrimeHeightJob row job104 (job104.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K4
def capsJ105K0 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(205,43)]
theorem paidJ105K0 : PrimeHeightJob row job105 (job105.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K0
end ClosedCusp.HighWheel.CommonWheel240At120

namespace ClosedCusp.HighWheel.CommonWheel240At120
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(102,4),(103,0),(103,1),(103,2),(103,3),(103,4),(104,0),(104,1),(104,2),(104,3),(104,4),(105,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job105=b := Option.some.inj jb
  subst b
  change job105.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ105K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At120

namespace ClosedCusp.HighWheel.CommonWheel240At132
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ105K1 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(202,43)]
theorem paidJ105K1 : PrimeHeightJob row job105 (job105.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K1
def capsJ105K2 : List (ℕ×ℕ) := [(182,38),(186,39),(188,40),(196,41),(198,42)]
theorem paidJ105K2 : PrimeHeightJob row job105 (job105.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K2
def capsJ105K3 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38),(188,40),(192,41)]
theorem paidJ105K3 : PrimeHeightJob row job105 (job105.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K3
def capsJ105K4 : List (ℕ×ℕ) := [(162,35),(168,36),(176,37),(182,38)]
theorem paidJ105K4 : PrimeHeightJob row job105 (job105.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K4
def capsJ105K5 : List (ℕ×ℕ) := [(162,35),(168,36),(172,37)]
theorem paidJ105K5 : PrimeHeightJob row job105 (job105.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K5
def capsJ106K0 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(172,37)]
theorem paidJ106K0 : PrimeHeightJob row job106 (job106.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K0
def capsJ106K1 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36)]
theorem paidJ106K1 : PrimeHeightJob row job106 (job106.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K1
def capsJ106K2 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(166,36)]
theorem paidJ106K2 : PrimeHeightJob row job106 (job106.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K2
def capsJ106K3 : List (ℕ×ℕ) := [(140,30),(146,31),(152,32),(155,33)]
theorem paidJ106K3 : PrimeHeightJob row job106 (job106.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K3
def capsJ106K4 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(147,32)]
theorem paidJ106K4 : PrimeHeightJob row job106 (job106.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K4
def capsJ107K0 : List (ℕ×ℕ) := [(136,29),(140,30),(145,31)]
theorem paidJ107K0 : PrimeHeightJob row job107 (job107.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K0
def capsJ107K1 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(143,31)]
theorem paidJ107K1 : PrimeHeightJob row job107 (job107.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K1
end ClosedCusp.HighWheel.CommonWheel240At132

namespace ClosedCusp.HighWheel.CommonWheel240At132
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(105,1),(105,2),(105,3),(105,4),(105,5),(106,0),(106,1),(106,2),(106,3),(106,4),(107,0),(107,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job107=b := Option.some.inj jb
  subst b
  change job107.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ107K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At132

namespace ClosedCusp.HighWheel.CommonWheel240At144
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ107K2 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30)]
theorem paidJ107K2 : PrimeHeightJob row job107 (job107.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K2
def capsJ107K3 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28),(134,29)]
theorem paidJ107K3 : PrimeHeightJob row job107 (job107.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K3
def capsJ107K4 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27)]
theorem paidJ107K4 : PrimeHeightJob row job107 (job107.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K4
def capsJ107K5 : List (ℕ×ℕ) := [(114,25),(120,26),(122,27)]
theorem paidJ107K5 : PrimeHeightJob row job107 (job107.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K5
def capsJ108K0 : List (ℕ×ℕ) := [(114,25),(120,26),(122,27)]
theorem paidJ108K0 : PrimeHeightJob row job108 (job108.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K0
def capsJ108K1 : List (ℕ×ℕ) := [(110,24),(114,25),(119,26)]
theorem paidJ108K1 : PrimeHeightJob row job108 (job108.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K1
def capsJ108K2 : List (ℕ×ℕ) := [(100,23),(110,24),(114,25)]
theorem paidJ108K2 : PrimeHeightJob row job108 (job108.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K2
def capsJ108K3 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ108K3 : PrimeHeightJob row job108 (job108.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K3
def capsJ108K4 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ108K4 : PrimeHeightJob row job108 (job108.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K4
def capsJ109K0 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ109K0 : PrimeHeightJob row job109 (job109.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K0
def capsJ109K1 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(110,24)]
theorem paidJ109K1 : PrimeHeightJob row job109 (job109.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K1
def capsJ109K2 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ109K2 : PrimeHeightJob row job109 (job109.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K2
end ClosedCusp.HighWheel.CommonWheel240At144

namespace ClosedCusp.HighWheel.CommonWheel240At144
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(107,2),(107,3),(107,4),(107,5),(108,0),(108,1),(108,2),(108,3),(108,4),(109,0),(109,1),(109,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job109=b := Option.some.inj jb
  subst b
  change job109.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ109K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At144

namespace ClosedCusp.HighWheel.CommonWheel240At156
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row240
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ109K3 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem paidJ109K3 : PrimeHeightJob row job109 (job109.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K3
def capsJ121K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ121K3 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K3 : PrimeHeightJob row job121 (job121.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K3
def capsJ121K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ121K4 : PrimeHeightJob row job121 (job121.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K4
def capsJ122K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K0 : PrimeHeightJob row job122 (job122.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K0
def capsJ122K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K1 : PrimeHeightJob row job122 (job122.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K1
def capsJ122K2 : List (ℕ×ℕ) := [(10,4)]
theorem paidJ122K2 : PrimeHeightJob row job122 (job122.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl (.slab .leaf .leaf)
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K2
def capsJ124K0 : List (ℕ×ℕ) := [(8,3)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2 244 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
end ClosedCusp.HighWheel.CommonWheel240At156

namespace ClosedCusp.HighWheel.CommonWheel240At156
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(109,3),(121,2),(121,3),(121,4),(122,0),(122,1),(122,2),(124,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job109=b := Option.some.inj jb
    subst b
    change job109.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ109K3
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
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K2
  subst pair
  have e : job124=b := Option.some.inj jb
  subst b
  change job124.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ124K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel240At156

namespace ClosedCusp.CommonWheel240All
open LegendreP2.Skeleton ActualS8Row240
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel240At0.indices, HighWheel.CommonWheel240At12.indices, HighWheel.CommonWheel240At24.indices, HighWheel.CommonWheel240At36.indices, HighWheel.CommonWheel240At48.indices, HighWheel.CommonWheel240At60.indices, HighWheel.CommonWheel240At72.indices, HighWheel.CommonWheel240At84.indices, HighWheel.CommonWheel240At96.indices, HighWheel.CommonWheel240At108.indices, HighWheel.CommonWheel240At120.indices, HighWheel.CommonWheel240At132.indices, HighWheel.CommonWheel240At144.indices, HighWheel.CommonWheel240At156.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At72.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At84.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At96.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At108.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At120.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At132.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel240At144.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel240At156.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel240All
