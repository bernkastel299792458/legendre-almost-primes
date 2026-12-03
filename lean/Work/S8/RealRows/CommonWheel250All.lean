import RowWheel
import S8.RealRows.ActualS8Row250
import Caps67u4
import CapsGroup113
import CapsGroup127
import S8.RealRows.Remainder
import Caps73u4
import Caps73u1
import CapsGroup109
import Caps67u1
import CapsGroup97
namespace ClosedCusp.HighWheel.CommonWheel250At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ115K0 : List (ℕ×ℕ) := [(22992,3293),(23132,3306),(23232,3319),(23392,3340),(23492,3351),(23580,3363),(23696,3377),(23820,3395),(23848,3400),(24048,3425),(24120,3433),(24280,3451),(24368,3466),(24528,3486),(24620,3495),(24752,3517),(24852,3529),(24988,3548),(24996,3550),(25232,3584),(25484,3618),(25512,3624),(25752,3654),(25772,3656),(25964,3684),(26256,3716),(26364,3730),(26492,3750),(26532,3753),(26796,3789)]
theorem paidJ115K0 : PrimeHeightJob row job115 (job115.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ115K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ115K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job115 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ115K0
def capsJ115K1 : List (ℕ×ℕ) := [(21740,3122),(21980,3155),(22208,3184),(22480,3222),(22524,3230),(22716,3255),(22760,3262),(22900,3279),(23068,3301),(23148,3308),(23424,3344),(23444,3347),(23604,3367),(23696,3377),(23832,3396),(24048,3425),(24060,3427),(24304,3457),(24448,3474),(24528,3486),(24632,3499),(24756,3518),(24852,3529),(24996,3550),(25108,3566),(25232,3584),(25448,3614),(25484,3618),(25512,3624),(25768,3655),(25980,3685),(26256,3716),(26492,3750)]
theorem paidJ115K1 : PrimeHeightJob row job115 (job115.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ115K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ115K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job115 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ115K1
def capsJ115K2 : List (ℕ×ℕ) := [(21116,3040),(21292,3062),(21480,3089),(21696,3116),(21908,3145),(21924,3148),(22064,3168),(22208,3184),(22392,3207),(22420,3212),(22604,3243),(22716,3255),(22760,3262),(22824,3270),(22900,3279),(22988,3292),(23016,3294),(23168,3313),(23232,3319),(23280,3329),(23512,3354),(23604,3367),(23696,3377),(23848,3400),(23964,3412),(24120,3433),(24220,3444),(24304,3457),(24528,3486),(24772,3519),(24996,3550),(25108,3566)]
theorem paidJ115K2 : PrimeHeightJob row job115 (job115.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ115K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ115K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job115 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ115K2
def capsJ115K3 : List (ℕ×ℕ) := [(20508,2964),(20656,2983),(20840,3006),(21064,3032),(21292,3062),(21328,3067),(21480,3089),(21520,3098),(21664,3113),(21768,3126),(21864,3139),(22064,3168),(22092,3171),(22208,3184),(22292,3196),(22332,3202),(22480,3222),(22524,3230),(22604,3243),(22760,3262),(22900,3279),(22992,3293),(23132,3306),(23260,3325),(23392,3340),(23424,3344),(23480,3349),(23604,3367),(23696,3377),(23848,3400),(24060,3427),(24304,3457),(24444,3472)]
theorem paidJ115K3 : PrimeHeightJob row job115 (job115.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ115K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ115K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job115 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ115K3
def capsJ115K4 : List (ℕ×ℕ) := [(19428,2817),(19540,2835),(19664,2850),(19824,2869),(20024,2894),(20152,2914),(20208,2923),(20244,2927),(20316,2940),(20376,2948),(20420,2954),(20552,2969),(20584,2974),(20700,2986),(20832,3004),(20856,3008),(20924,3015),(21032,3028),(21064,3032),(21120,3041),(21180,3046),(21292,3062),(21328,3067),(21460,3086),(21492,3093),(21608,3107),(21696,3116),(21740,3122),(21780,3128),(21864,3139),(21968,3154),(21992,3158),(22064,3168),(22164,3179),(22180,3182),(22292,3196),(22404,3210),(22432,3214),(22548,3235),(22604,3243),(22684,3250),(22824,3270),(22840,3273),(22860,3274),(22988,3292),(23168,3313),(23392,3340),(23644,3374),(23820,3395)]
theorem paidJ115K4 : PrimeHeightJob row job115 (job115.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ115K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ115K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job115 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ115K4
def capsJ115K5 : List (ℕ×ℕ) := [(19348,2804),(19472,2826),(19628,2845),(19816,2868),(20032,2895),(20068,2900),(20172,2917),(20280,2933),(20400,2951),(20552,2969),(20744,2990),(20808,3000),(20832,3004),(20924,3015),(21064,3032),(21196,3050),(21360,3071),(21492,3093),(21560,3102),(21640,3110),(21664,3113),(21780,3128),(21864,3139),(21984,3156),(22092,3171),(22208,3184),(22332,3202),(22472,3220)]
theorem paidJ115K5 : PrimeHeightJob row job115 (job115.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ115K5 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ115K5.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job115 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ115K5
def capsJ116K0 : List (ℕ×ℕ) := [(18440,2679),(18612,2704),(18808,2729),(18972,2758),(19128,2772),(19192,2781),(19272,2793),(19416,2814),(19540,2835),(19624,2844),(19688,2853),(19812,2867),(19856,2873),(19880,2876),(19896,2880),(19932,2886),(20016,2893),(20068,2900),(20128,2910),(20220,2924),(20312,2939),(20376,2948),(20420,2954),(20540,2966),(20552,2969),(20596,2975),(20656,2983),(20764,2993),(20808,3000),(20924,3015),(21000,3024),(21052,3031),(21196,3050),(21228,3054),(21336,3068),(21464,3087),(21480,3089),(21520,3098),(21640,3110),(21816,3133),(22000,3160),(22180,3182),(22332,3202)]
theorem paidJ116K0 : PrimeHeightJob row job116 (job116.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K0
def capsJ116K1 : List (ℕ×ℕ) := [(17848,2605),(17916,2613),(18000,2622),(18100,2634),(18188,2649),(18296,2663),(18436,2678),(18572,2699),(18732,2719),(18868,2742),(18996,2762),(19192,2781),(19224,2786),(19264,2792),(19296,2798),(19328,2801),(19356,2806),(19392,2810),(19404,2811),(19440,2818),(19464,2824),(19472,2826),(19480,2828),(19488,2829),(19504,2831),(19528,2833),(19540,2835),(19568,2838),(19576,2839),(19596,2841),(19628,2845),(19664,2850),(19708,2856),(19728,2858),(19760,2863),(19824,2869),(19884,2877),(19940,2888),(20040,2896),(20132,2911),(20208,2923),(20280,2933),(20356,2944),(20448,2957),(20552,2969),(20656,2983),(20808,3000),(20964,3021),(21136,3043),(21260,3057)]
theorem paidJ116K1 : PrimeHeightJob row job116 (job116.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K1
def capsJ116K2 : List (ℕ×ℕ) := [(17376,2540),(17444,2549),(17520,2559),(17620,2571),(17700,2584),(17776,2597),(17896,2608),(18028,2626),(18164,2645),(18316,2665),(18496,2686),(18660,2713),(18700,2717),(18752,2722),(18816,2730),(18856,2737),(18892,2745),(18924,2750),(18956,2755),(18984,2759),(19008,2763),(19056,2767),(19160,2774),(19184,2778),(19228,2788),(19308,2799),(19404,2811),(19468,2825),(19528,2833),(19620,2843),(19708,2856),(19824,2869),(19932,2886),(20076,2901),(20204,2922),(20316,2940),(20448,2957),(20612,2977),(20700,2986)]
theorem paidJ116K2 : PrimeHeightJob row job116 (job116.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K2
def capsJ116K3 : List (ℕ×ℕ) := [(16500,2422),(16596,2435),(16704,2452),(16828,2466),(16952,2485),(17080,2502),(17196,2514),(17264,2524),(17316,2531),(17436,2547),(17444,2549),(17576,2565),(17648,2576),(17712,2587),(17736,2591),(17800,2599),(17864,2606),(17900,2609),(18000,2622),(18032,2628),(18112,2637),(18228,2654),(18240,2655),(18380,2673),(18436,2678),(18452,2682),(18528,2692),(18624,2705),(18660,2713),(18688,2716),(18732,2719),(18844,2735),(18856,2737),(18928,2751),(18996,2762),(19160,2774),(19192,2781),(19280,2796),(19392,2810),(19416,2814),(19540,2835),(19688,2853),(19856,2873),(20016,2893),(20128,2910)]
theorem paidJ116K3 : PrimeHeightJob row job116 (job116.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K3
def capsJ116K4 : List (ℕ×ℕ) := [(16176,2378),(16268,2394),(16396,2408),(16528,2427),(16668,2447),(16776,2460),(16820,2465),(16872,2473),(16968,2487),(17072,2500),(17080,2502),(17232,2518),(17384,2541),(17460,2551),(17532,2562),(17640,2573),(17684,2581),(17736,2591),(17848,2605),(17940,2617),(18032,2628),(18096,2633),(18108,2636),(18184,2648),(18268,2658),(18276,2660),(18348,2670),(18372,2672),(18496,2686),(18592,2702),(18724,2719),(18856,2737),(18972,2758),(19128,2773)]
theorem paidJ116K4 : PrimeHeightJob row job116 (job116.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ116K4 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ116K4.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job116 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ116K4
def capsJ117K0 : List (ℕ×ℕ) := [(15628,2305),(15736,2319),(15840,2334),(15932,2349),(16052,2364),(16200,2382),(16252,2391),(16308,2397),(16396,2408),(16476,2420),(16500,2422),(16596,2435),(16648,2444),(16704,2452),(16784,2461),(16828,2466),(16860,2470),(16912,2480),(16968,2487),(16976,2489),(17048,2499),(17128,2507),(17240,2520),(17316,2531),(17368,2538),(17412,2544),(17444,2549),(17500,2556),(17576,2565),(17648,2576),(17712,2587),(17776,2597),(17864,2606),(17932,2616),(17972,2619),(18104,2635),(18228,2654),(18368,2671),(18528,2692),(18660,2713)]
theorem paidJ117K0 : PrimeHeightJob row job117 (job117.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K0
end ClosedCusp.HighWheel.CommonWheel250At0

namespace ClosedCusp.HighWheel.CommonWheel250At0
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(115,0),(115,1),(115,2),(115,3),(115,4),(115,5),(116,0),(116,1),(116,2),(116,3),(116,4),(117,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job115=b := Option.some.inj jb
    subst b
    change job115.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ115K0
  rcases hp with rfl | hp
  · have e : job115=b := Option.some.inj jb
    subst b
    change job115.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ115K1
  rcases hp with rfl | hp
  · have e : job115=b := Option.some.inj jb
    subst b
    change job115.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ115K2
  rcases hp with rfl | hp
  · have e : job115=b := Option.some.inj jb
    subst b
    change job115.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ115K3
  rcases hp with rfl | hp
  · have e : job115=b := Option.some.inj jb
    subst b
    change job115.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ115K4
  rcases hp with rfl | hp
  · have e : job115=b := Option.some.inj jb
    subst b
    change job115.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ115K5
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
  subst pair
  have e : job117=b := Option.some.inj jb
  subst b
  change job117.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ117K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At0

namespace ClosedCusp.HighWheel.CommonWheel250At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ117K1 : List (ℕ×ℕ) := [(15208,2250),(15280,2260),(15396,2273),(15520,2289),(15672,2308),(15780,2325),(15820,2331),(15848,2336),(15928,2348),(15972,2353),(16036,2360),(16092,2369),(16172,2377),(16204,2384),(16308,2397),(16392,2407),(16444,2416),(16448,2417),(16528,2427),(16596,2435),(16668,2447),(16756,2456),(16768,2458),(16868,2472),(16944,2484),(16976,2489),(16984,2491),(17012,2493),(17076,2501),(17080,2502),(17148,2510),(17240,2520),(17332,2534),(17368,2538),(17436,2547),(17560,2563),(17648,2576),(17764,2594),(17904,2610),(18024,2625)]
theorem paidJ117K1 : PrimeHeightJob row job117 (job117.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K1
def capsJ117K2 : List (ℕ×ℕ) := [(14804,2195),(14884,2207),(14948,2218),(15040,2229),(15116,2239),(15236,2253),(15336,2267),(15384,2272),(15428,2278),(15532,2291),(15556,2294),(15664,2307),(15712,2315),(15780,2325),(15896,2344),(15948,2352),(16032,2359),(16044,2361),(16132,2372),(16176,2378),(16204,2384),(16292,2395),(16308,2397),(16432,2413),(16500,2422),(16548,2429),(16608,2438),(16668,2447),(16756,2456),(16820,2465),(16840,2468),(16900,2478),(16920,2481),(16984,2491),(17080,2502),(17212,2516),(17360,2536),(17516,2558),(17532,2562)]
theorem paidJ117K2 : PrimeHeightJob row job117 (job117.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K2
def capsJ117K3 : List (ℕ×ℕ) := [(14044,2089),(14172,2104),(14288,2119),(14424,2140),(14520,2156),(14552,2161),(14592,2167),(14684,2177),(14700,2179),(14784,2190),(14852,2201),(14872,2205),(14980,2219),(15008,2225),(15040,2229),(15064,2234),(15116,2239),(15168,2244),(15204,2248),(15240,2254),(15276,2259),(15328,2265),(15344,2269),(15428,2278),(15520,2289),(15552,2293),(15624,2304),(15688,2311),(15712,2315),(15736,2319),(15800,2330),(15820,2331),(15848,2336),(15876,2339),(15932,2349),(15940,2351),(16000,2356),(16092,2369),(16200,2382),(16252,2391),(16308,2397),(16440,2414),(16580,2433),(16732,2454),(16892,2477),(17076,2501)]
theorem paidJ117K3 : PrimeHeightJob row job117 (job117.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K3
def capsJ117K4 : List (ℕ×ℕ) := [(13584,2023),(13684,2038),(13808,2055),(13952,2074),(14052,2090),(14100,2096),(14168,2103),(14260,2118),(14376,2133),(14428,2141),(14468,2148),(14476,2150),(14536,2158),(14580,2165),(14656,2173),(14708,2182),(14724,2183),(14796,2193),(14852,2201),(14872,2205),(14940,2216),(14988,2220),(15008,2225),(15020,2227),(15048,2230),(15060,2232),(15092,2236),(15104,2238),(15120,2240),(15168,2244),(15216,2251),(15276,2259),(15340,2268),(15420,2276),(15484,2286),(15520,2289),(15564,2296),(15624,2304),(15724,2318),(15824,2332),(15932,2349),(16056,2365),(16148,2375)]
theorem paidJ117K4 : PrimeHeightJob row job117 (job117.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K4 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K4.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K4
def capsJ118K0 : List (ℕ×ℕ) := [(13240,1980),(13292,1983),(13344,1991),(13384,2000),(13440,2005),(13500,2014),(13584,2023),(13668,2036),(13748,2049),(13860,2061),(13968,2077),(14076,2092),(14212,2110),(14228,2113),(14240,2115),(14252,2117),(14284,2119),(14320,2124),(14340,2128),(14364,2130),(14368,2132),(14404,2137),(14432,2142),(14460,2146),(14476,2150),(14488,2152),(14496,2153),(14520,2156),(14540,2159),(14564,2162),(14584,2166),(14604,2169),(14644,2172),(14688,2178),(14732,2184),(14784,2190),(14840,2198),(14884,2207),(14924,2213),(14948,2218),(15000,2223),(15052,2231),(15108,2238),(15192,2246),(15276,2259),(15384,2272),(15516,2288),(15584,2300)]
theorem paidJ118K0 : PrimeHeightJob row job118 (job118.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K0
def capsJ118K1 : List (ℕ×ℕ) := [(12944,1936),(13032,1950),(13132,1963),(13232,1978),(13352,1993),(13400,2001),(13484,2011),(13584,2023),(13640,2031),(13684,2038),(13712,2044),(13788,2053),(13872,2064),(13900,2068),(13948,2073),(14016,2084),(14024,2086),(14080,2094),(14168,2103),(14220,2111),(14260,2118),(14360,2130),(14376,2133),(14424,2140),(14460,2146),(14476,2150),(14508,2154),(14544,2160),(14580,2165),(14640,2171),(14672,2174),(14700,2179),(14736,2185),(14772,2188),(14848,2199),(14916,2211),(14988,2220),(15052,2231),(15120,2240),(15216,2251),(15280,2260)]
theorem paidJ118K1 : PrimeHeightJob row job118 (job118.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K1
def capsJ118K2 : List (ℕ×ℕ) := [(12600,1889),(12676,1901),(12760,1912),(12860,1926),(12960,1941),(13032,1950),(13080,1955),(13096,1959),(13160,1967),(13192,1974),(13232,1978),(13324,1988),(13344,1991),(13408,2003),(13500,2014),(13508,2015),(13560,2021),(13624,2030),(13684,2038),(13744,2048),(13748,2049),(13824,2058),(13836,2059),(13920,2070),(13980,2079),(14016,2084),(14052,2090),(14100,2096),(14112,2098),(14168,2103),(14228,2113),(14308,2122),(14336,2127),(14376,2133),(14440,2143),(14496,2153),(14564,2162),(14644,2172),(14732,2184),(14836,2197),(14868,2204)]
theorem paidJ118K2 : PrimeHeightJob row job118 (job118.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K2
def capsJ118K3 : List (ℕ×ℕ) := [(11908,1792),(11940,1799),(11996,1805),(12056,1813),(12112,1823),(12196,1831),(12276,1843),(12348,1855),(12436,1867),(12516,1880),(12612,1892),(12740,1907),(12752,1911),(12760,1912),(12772,1914),(12780,1915),(12808,1917),(12824,1921),(12844,1923),(12860,1926),(12900,1929),(12940,1935),(12960,1941),(12984,1944),(13020,1947),(13064,1953),(13096,1959),(13128,1962),(13144,1964),(13176,1971),(13200,1975),(13240,1980),(13308,1985),(13312,1986),(13368,1997),(13440,2005),(13472,2008),(13516,2016),(13604,2027),(13684,2038),(13780,2052),(13896,2067),(14016,2084),(14152,2102),(14312,2123),(14460,2146)]
theorem paidJ118K3 : PrimeHeightJob row job118 (job118.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K3
def capsJ118K4 : List (ℕ×ℕ) := [(11360,1719),(11432,1731),(11524,1742),(11616,1756),(11720,1770),(11740,1775),(11792,1782),(11820,1784),(11888,1790),(11944,1801),(11980,1804),(12084,1818),(12096,1820),(12200,1832),(12212,1834),(12268,1842),(12288,1844),(12336,1853),(12356,1857),(12448,1868),(12472,1872),(12520,1882),(12608,1891),(12616,1893),(12660,1897),(12708,1906),(12740,1907),(12764,1913),(12828,1922),(12860,1926),(12912,1932),(12992,1944),(13080,1955),(13144,1964),(13172,1969),(13216,1977),(13292,1983),(13400,2001),(13540,2018),(13684,2038),(13692,2041)]
theorem paidJ118K4 : PrimeHeightJob row job118 (job118.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K4 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K4.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K4
def capsJ119K0 : List (ℕ×ℕ) := [(11296,1711),(11372,1721),(11452,1733),(11552,1745),(11640,1759),(11700,1766),(11744,1776),(11792,1782),(11888,1790),(11980,1804),(12084,1818),(12112,1823),(12120,1824),(12196,1831),(12288,1844),(12356,1857),(12448,1868),(12520,1882),(12560,1885),(12608,1891),(12660,1897),(12708,1906),(12764,1913),(12828,1922),(12912,1932),(12992,1944),(13020,1947)]
theorem paidJ119K0 : PrimeHeightJob row job119 (job119.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K0
def capsJ119K1 : List (ℕ×ℕ) := [(11000,1669),(11072,1679),(11136,1690),(11172,1694),(11208,1700),(11232,1702),(11296,1711),(11372,1721),(11376,1722),(11400,1725),(11424,1728),(11432,1731),(11452,1733),(11476,1737),(11552,1745),(11580,1750),(11620,1757),(11640,1759),(11684,1763),(11700,1766),(11728,1772),(11760,1777),(11764,1779),(11768,1780),(11772,1781),(11812,1783),(11820,1784),(11844,1787),(11888,1790),(11920,1794),(11980,1804),(12000,1806),(12040,1809),(12064,1814),(12120,1824),(12152,1827),(12200,1832),(12224,1835),(12264,1841),(12288,1844),(12340,1854),(12356,1857),(12396,1862),(12432,1866),(12448,1868),(12456,1870),(12472,1872),(12500,1877),(12504,1878),(12508,1879),(12528,1883),(12564,1886),(12612,1892),(12616,1893),(12668,1899),(12684,1902),(12740,1907),(12812,1918),(12900,1929),(12956,1940)]
theorem paidJ119K1 : PrimeHeightJob row job119 (job119.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K1
def capsJ119K2 : List (ℕ×ℕ) := [(10716,1627),(10776,1638),(10844,1648),(10912,1658),(11000,1669),(11072,1679),(11088,1682),(11112,1686),(11160,1693),(11188,1696),(11208,1700),(11264,1707),(11296,1711),(11328,1715),(11340,1716),(11416,1727),(11440,1732),(11464,1736),(11504,1739),(11552,1745),(11584,1752),(11600,1753),(11640,1759),(11688,1764),(11700,1766),(11740,1775),(11772,1781),(11820,1784),(11848,1788),(11888,1790),(11912,1793),(11928,1796),(11952,1802),(12000,1806),(12056,1813),(12104,1821),(12108,1822),(12164,1828),(12188,1829),(12268,1842),(12340,1854),(12420,1865),(12500,1877),(12600,1889),(12604,1890)]
theorem paidJ119K2 : PrimeHeightJob row job119 (job119.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K2
end ClosedCusp.HighWheel.CommonWheel250At12

namespace ClosedCusp.HighWheel.CommonWheel250At12
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(117,1),(117,2),(117,3),(117,4),(118,0),(118,1),(118,2),(118,3),(118,4),(119,0),(119,1),(119,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job118=b := Option.some.inj jb
    subst b
    change job118.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ118K1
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
  subst pair
  have e : job119=b := Option.some.inj jb
  subst b
  change job119.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ119K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At12

namespace ClosedCusp.HighWheel.CommonWheel250At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ119K3 : List (ℕ×ℕ) := [(10132,1549),(10176,1554),(10272,1565),(10348,1574),(10372,1579),(10432,1588),(10476,1595),(10480,1596),(10532,1601),(10568,1604),(10612,1611),(10628,1614),(10664,1618),(10672,1619),(10732,1631),(10740,1632),(10776,1638),(10828,1644),(10836,1645),(10840,1647),(10848,1649),(10884,1652),(10912,1658),(10932,1660),(10964,1663),(10980,1666),(11032,1671),(11052,1674),(11060,1676),(11084,1681),(11104,1685),(11120,1688),(11136,1690),(11160,1693),(11204,1699),(11228,1701),(11232,1702),(11260,1706),(11296,1711),(11304,1713),(11308,1714),(11340,1716),(11372,1721),(11380,1723),(11392,1724),(11424,1728),(11440,1732),(11452,1733),(11464,1736),(11484,1738),(11512,1741),(11524,1742),(11556,1746),(11580,1750),(11584,1752),(11620,1757),(11632,1758),(11640,1759),(11676,1762),(11708,1768),(11720,1770),(11728,1772),(11760,1777),(11764,1779),(11812,1783),(11820,1784),(11844,1787),(11900,1791),(11940,1799),(11980,1804),(12048,1810),(12080,1817),(12200,1832),(12264,1841)]
theorem paidJ119K3 : PrimeHeightJob row job119 (job119.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K3 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K3.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K3
def capsJ119K4 : List (ℕ×ℕ) := [(9588,1470),(9644,1478),(9728,1487),(9796,1499),(9888,1509),(9948,1518),(9968,1524),(9976,1527),(10012,1532),(10056,1536),(10100,1544),(10144,1550),(10152,1551),(10216,1558),(10252,1564),(10276,1566),(10296,1568),(10308,1570),(10356,1576),(10376,1580),(10380,1581),(10412,1584),(10440,1589),(10456,1592),(10464,1594),(10516,1599),(10584,1607),(10628,1614),(10672,1619),(10700,1625),(10712,1626),(10740,1632),(10756,1634),(10776,1638),(10800,1640),(10820,1642),(10836,1645),(10860,1651),(10888,1653),(10896,1655),(10928,1659),(10968,1664),(10980,1666),(11032,1671),(11068,1678),(11076,1680),(11116,1687),(11160,1693),(11204,1699),(11260,1706),(11328,1715),(11412,1726),(11476,1737),(11556,1746),(11604,1754)]
theorem paidJ119K4 : PrimeHeightJob row job119 (job119.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K4 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K4.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K4
def capsJ119K5 : List (ℕ×ℕ) := [(9492,1458),(9532,1464),(9588,1470),(9664,1479),(9744,1490),(9820,1503),(9828,1504),(9888,1509),(9952,1519),(9988,1529),(10052,1535),(10104,1545),(10152,1551),(10168,1553),(10176,1554),(10216,1558),(10236,1562),(10252,1564),(10304,1569),(10360,1577),(10424,1586),(10464,1594),(10532,1601),(10548,1602),(10576,1606),(10608,1611),(10616,1612),(10644,1616),(10692,1623),(10724,1630),(10756,1634),(10800,1640),(10840,1647),(10888,1653),(10932,1660),(10980,1666),(10996,1668)]
theorem paidJ119K5 : PrimeHeightJob row job119 (job119.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K5 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K5.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K5
def capsJ120K0 : List (ℕ×ℕ) := [(9332,1437),(9384,1444),(9436,1451),(9508,1460),(9588,1470),(9700,1483),(9764,1494),(9796,1499),(9848,1505),(9948,1518),(9988,1529),(10016,1533),(10064,1538),(10100,1544),(10104,1545),(10144,1550),(10152,1551),(10216,1558),(10296,1568),(10360,1577),(10380,1581),(10412,1584),(10456,1592),(10460,1593),(10508,1598),(10516,1599),(10584,1607),(10644,1616),(10716,1627),(10780,1639),(10844,1648),(10884,1652)]
theorem paidJ120K0 : PrimeHeightJob row job120 (job120.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K0
def capsJ120K1 : List (ℕ×ℕ) := [(9076,1401),(9124,1407),(9168,1415),(9240,1421),(9308,1433),(9372,1443),(9408,1446),(9452,1453),(9508,1460),(9548,1465),(9568,1468),(9636,1476),(9644,1478),(9736,1489),(9744,1490),(9796,1499),(9820,1503),(9868,1507),(9932,1515),(9944,1517),(9972,1525),(10000,1530),(10064,1538),(10084,1542),(10104,1545),(10120,1548),(10144,1550),(10176,1554),(10188,1556),(10220,1559),(10276,1566),(10340,1573),(10348,1574),(10420,1585),(10480,1596),(10576,1606),(10672,1619),(10700,1625)]
theorem paidJ120K1 : PrimeHeightJob row job120 (job120.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K1
def capsJ120K2 : List (ℕ×ℕ) := [(8624,1333),(8692,1342),(8760,1353),(8832,1364),(8908,1375),(8944,1380),(8976,1387),(9000,1392),(9032,1395),(9060,1397),(9072,1400),(9124,1407),(9140,1410),(9160,1413),(9212,1418),(9224,1420),(9244,1423),(9272,1428),(9288,1430),(9300,1432),(9328,1436),(9332,1437),(9352,1440),(9364,1441),(9408,1446),(9432,1450),(9452,1453),(9508,1460),(9524,1462),(9548,1465),(9568,1468),(9600,1472),(9640,1477),(9700,1483),(9736,1489),(9756,1492),(9812,1501),(9820,1503),(9888,1509),(9944,1517),(9960,1521),(10012,1532),(10052,1535),(10080,1540),(10152,1551),(10236,1562),(10352,1575),(10404,1583)]
theorem paidJ120K2 : PrimeHeightJob row job120 (job120.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K2 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K2.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K2
def capsJ120K3 : List (ℕ×ℕ) := [(8184,1272),(8240,1282),(8248,1283),(8320,1291),(8324,1292),(8388,1301),(8400,1302),(8408,1305),(8464,1311),(8488,1314),(8496,1316),(8512,1318),(8532,1321),(8536,1322),(8540,1323),(8600,1328),(8616,1331),(8620,1332),(8644,1336),(8688,1341),(8700,1343),(8704,1344),(8712,1345),(8724,1347),(8752,1352),(8760,1353),(8792,1356),(8800,1358),(8820,1360),(8824,1362),(8832,1364),(8868,1370),(8872,1371),(8908,1375),(8916,1377),(8932,1379),(8944,1380),(8948,1381),(8964,1384),(8976,1387),(8980,1388),(8984,1389),(9000,1392),(9004,1394),(9032,1395),(9036,1396),(9060,1397),(9064,1399),(9076,1401),(9092,1404),(9120,1406),(9124,1407),(9128,1408),(9144,1411),(9160,1413),(9168,1415),(9196,1416),(9212,1418),(9216,1419),(9224,1420),(9244,1423),(9248,1424),(9256,1425),(9272,1428),(9288,1430),(9308,1433),(9320,1434),(9328,1436),(9332,1437),(9340,1439),(9352,1440),(9364,1441),(9368,1442),(9404,1445),(9408,1446),(9424,1449),(9452,1453),(9484,1457),(9496,1459),(9508,1460),(9560,1467),(9568,1468),(9592,1471),(9644,1478),(9680,1480),(9744,1490),(9756,1492),(9848,1505)]
theorem paidJ120K3 : PrimeHeightJob row job120 (job120.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K3
def capsJ121K1 : List (ℕ×ℕ) := [(7728,1207),(7788,1214),(7856,1223),(7872,1226),(7940,1235),(7996,1245),(8040,1251),(8052,1254),(8076,1257),(8116,1263),(8120,1264),(8140,1267),(8176,1271),(8184,1272),(8220,1278),(8232,1280),(8248,1283),(8256,1284),(8268,1286),(8300,1289),(8304,1290),(8320,1291),(8332,1294),(8344,1297),(8380,1299),(8400,1302),(8416,1307),(8452,1310),(8472,1311),(8476,1312),(8492,1315),(8532,1321),(8536,1322),(8564,1326),(8600,1328),(8608,1329),(8664,1337),(8668,1338),(8700,1343),(8712,1345),(8724,1347),(8752,1352),(8760,1353),(8792,1356),(8820,1360),(8828,1363),(8856,1367),(8868,1370),(8896,1372),(8904,1374),(8932,1379),(8964,1384),(8984,1389),(9000,1392),(9032,1395),(9060,1397)]
theorem paidJ121K1 : PrimeHeightJob row job121 (job121.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K1
def capsJ121K3 : List (ℕ×ℕ) := [(6936,1093),(6984,1101),(7036,1109),(7060,1112),(7088,1117),(7096,1118),(7144,1125),(7156,1128),(7176,1130),(7200,1133),(7208,1136),(7232,1138),(7264,1143),(7268,1145),(7284,1146),(7300,1148),(7312,1150),(7320,1151),(7332,1154),(7336,1155),(7352,1158),(7364,1160),(7392,1161),(7404,1163),(7412,1164),(7460,1167),(7504,1175),(7516,1177),(7540,1181),(7576,1182),(7600,1186),(7620,1189),(7652,1194),(7656,1195),(7684,1200),(7692,1200),(7704,1202),(7712,1204),(7760,1209),(7780,1213),(7800,1215),(7828,1218),(7832,1219),(7856,1223),(7872,1226),(7896,1229),(7920,1232),(7940,1235),(7960,1239),(7972,1241),(8024,1249),(8076,1257),(8080,1259),(8124,1265),(8144,1268),(8188,1273),(8208,1277),(8248,1283),(8324,1292),(8368,1298)]
theorem paidJ121K3 : PrimeHeightJob row job121 (job121.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K3 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K3.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K3
def capsJ121K4 : List (ℕ×ℕ) := [(6760,1068),(6812,1076),(6876,1084),(6928,1092),(6936,1093),(6984,1101),(7004,1104),(7024,1107),(7036,1109),(7076,1114),(7088,1117),(7096,1118),(7116,1122),(7144,1125),(7148,1126),(7156,1128),(7188,1131),(7200,1133),(7204,1135),(7228,1137),(7256,1141),(7264,1143),(7284,1146),(7308,1149),(7312,1150),(7320,1151),(7332,1154),(7336,1155),(7340,1156),(7348,1157),(7352,1158),(7360,1159),(7364,1160),(7392,1161),(7416,1165),(7456,1167),(7468,1169),(7500,1173),(7504,1175),(7516,1177),(7532,1180),(7596,1185),(7628,1191),(7640,1193),(7656,1195),(7668,1197),(7704,1202),(7760,1209),(7768,1210),(7828,1218),(7896,1229)]
theorem paidJ121K4 : PrimeHeightJob row job121 (job121.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K4 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K4.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K4
def capsJ122K2 : List (ℕ×ℕ) := [(5920,944),(5964,949),(5992,953),(6008,957),(6020,959),(6044,964),(6060,967),(6096,970),(6104,973),(6112,974),(6136,977),(6140,978),(6144,979),(6180,983),(6192,985),(6208,987),(6224,990),(6232,991),(6248,992),(6256,993),(6264,994),(6276,997),(6284,999),(6292,1000),(6300,1001),(6316,1004),(6328,1005),(6336,1006),(6348,1007),(6380,1011),(6396,1013),(6400,1014),(6408,1015),(6420,1018),(6424,1019),(6432,1020),(6440,1021),(6448,1022),(6452,1023),(6472,1025),(6480,1026),(6512,1030),(6516,1031),(6520,1033),(6540,1034),(6552,1036),(6556,1037),(6560,1039),(6576,1042),(6580,1043),(6584,1044),(6588,1045),(6604,1046),(6612,1047),(6624,1048),(6636,1050),(6640,1051),(6644,1052),(6648,1053),(6652,1054),(6668,1055),(6676,1056),(6688,1058),(6692,1059),(6696,1060),(6724,1061),(6736,1063),(6740,1064),(6748,1066),(6780,1070),(6788,1072),(6808,1075),(6812,1076),(6820,1077),(6832,1078),(6844,1079),(6852,1080),(6856,1081),(6876,1084),(6888,1087),(6892,1088),(6904,1089),(6928,1092),(6936,1093),(6960,1097),(6976,1099),(6984,1101),(7012,1106),(7060,1112),(7072,1113)]
theorem paidJ122K2 : PrimeHeightJob row job122 (job122.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K2
def capsJ122K3 : List (ℕ×ℕ) := [(5756,912),(5808,921),(5880,929),(5964,941),(6049,954),(6152,968),(6188,973),(6256,981),(6282,987),(6329,993),(6372,1000),(6432,1007),(6480,1017),(6534,1025),(6582,1033),(6640,1040),(6692,1048)]
theorem paidJ122K3 : PrimeHeightJob row job122 (job122.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K3 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K3.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K3
end ClosedCusp.HighWheel.CommonWheel250At24

namespace ClosedCusp.HighWheel.CommonWheel250At24
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(119,3),(119,4),(119,5),(120,0),(120,1),(120,2),(120,3),(121,1),(121,3),(121,4),(122,2),(122,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K2
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K3
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K1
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
    change job122.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K2
  subst pair
  have e : job122=b := Option.some.inj jb
  subst b
  change job122.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ122K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At24

namespace ClosedCusp.HighWheel.CommonWheel250At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ122K4 : List (ℕ×ℕ) := [(5616,889),(5670,897),(5732,908),(5796,918),(5836,924),(5910,934),(5966,942),(5976,944),(6006,948),(6040,953),(6060,956),(6098,962),(6102,963),(6172,969),(6250,980),(6330,993),(6414,1005),(6492,1019),(6518,1022)]
theorem paidJ122K4 : PrimeHeightJob row job122 (job122.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K4 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K4
def capsJ123K0 : List (ℕ×ℕ) := [(5570,883),(5592,885),(5616,889),(5634,892),(5652,895),(5678,898),(5698,902),(5726,906),(5737,910),(5756,912),(5766,915),(5768,916),(5790,917),(5806,920),(5820,923),(5856,925),(5886,931),(5900,933),(5948,938),(5976,944),(6020,950),(6054,955),(6098,962),(6172,969),(6250,980),(6316,992),(6342,995)]
theorem paidJ123K0 : PrimeHeightJob row job123 (job123.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K0
def capsJ123K1 : List (ℕ×ℕ) := [(5268,843),(5282,845),(5292,847),(5300,849),(5310,850),(5324,852),(5344,854),(5364,857),(5370,860),(5376,861),(5396,862),(5424,865),(5462,870),(5502,876),(5558,882),(5622,891),(5698,902),(5762,913),(5836,924),(5942,936),(6040,953),(6172,969),(6286,988),(6346,996)]
theorem paidJ123K1 : PrimeHeightJob row job123 (job123.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K1 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K1
def capsJ123K2 : List (ℕ×ℕ) := [(5032,809),(5082,816),(5138,825),(5186,831),(5266,842),(5348,855),(5364,857),(5402,863),(5446,868),(5454,870),(5544,879),(5558,882),(5616,889),(5708,903),(5806,920),(5910,934),(6006,948)]
theorem paidJ123K2 : PrimeHeightJob row job123 (job123.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K2
def capsJ123K3 : List (ℕ×ℕ) := [(4892,787),(4946,795),(4984,803),(5040,810),(5112,819),(5186,831),(5228,836),(5266,842),(5286,846),(5324,852),(5364,857),(5402,863),(5466,871),(5544,879),(5646,894),(5686,900)]
theorem paidJ123K3 : PrimeHeightJob row job123 (job123.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K3
def capsJ123K4 : List (ℕ×ℕ) := [(4742,767),(4772,770),(4802,776),(4838,780),(4890,786),(4944,794),(4996,804),(5042,811),(5066,813),(5090,817),(5118,820),(5124,821),(5138,825),(5176,828),(5180,829),(5222,835),(5266,842),(5299,849),(5348,855),(5396,862),(5462,870),(5532,877)]
theorem paidJ123K4 : PrimeHeightJob row job123 (job123.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K4 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K4.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K4
def capsJ123K5 : List (ℕ×ℕ) := [(4714,760),(4754,769),(4802,776),(4860,783),(4928,793),(4996,804),(5032,809),(5042,811),(5068,814),(5118,820),(5176,828),(5234,837),(5292,847),(5364,857),(5370,860)]
theorem paidJ123K5 : PrimeHeightJob row job123 (job123.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K5
def capsJ124K0 : List (ℕ×ℕ) := [(4508,732),(4566,738),(4634,748),(4646,752),(4690,757),(4712,759),(4734,765),(4780,772),(4798,775),(4838,780),(4890,786),(4900,789),(4946,795),(4950,796),(4960,799),(4967,800),(4974,801),(4984,803),(5004,805),(5040,810),(5082,816),(5112,819),(5130,823),(5184,830),(5250,839),(5310,850)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
def capsJ124K1 : List (ℕ×ℕ) := [(4276,694),(4330,701),(4374,709),(4427,717),(4458,725),(4500,730),(4536,734),(4552,737),(4580,740),(4622,744),(4628,746),(4643,750),(4670,755),(4696,758),(4712,759),(4740,766),(4754,769),(4772,770),(4802,776),(4838,780),(4890,786),(4944,794),(4996,804),(5042,811),(5090,817)]
theorem paidJ124K1 : PrimeHeightJob row job124 (job124.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K1 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K1.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K1
def capsJ124K2 : List (ℕ×ℕ) := [(4164,678),(4208,685),(4254,692),(4314,699),(4374,709),(4412,715),(4430,719),(4436,720),(4451,724),(4470,726),(4494,728),(4512,733),(4536,734),(4548,736),(4606,742),(4643,750),(4690,757),(4734,765),(4776,771),(4822,779)]
theorem paidJ124K2 : PrimeHeightJob row job124 (job124.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K2
def capsJ124K3 : List (ℕ×ℕ) := [(4026,658),(4036,660),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4686,756)]
theorem paidJ124K3 : PrimeHeightJob row job124 (job124.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K3
def capsJ124K4 : List (ℕ×ℕ) := [(3820,626),(3842,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4566,738)]
theorem paidJ124K4 : PrimeHeightJob row job124 (job124.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K4
end ClosedCusp.HighWheel.CommonWheel250At36

namespace ClosedCusp.HighWheel.CommonWheel250At36
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(122,4),(123,0),(123,1),(123,2),(123,3),(123,4),(123,5),(124,0),(124,1),(124,2),(124,3),(124,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K4
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K0
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K1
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
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K4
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
  subst pair
  have e : job124=b := Option.some.inj jb
  subst b
  change job124.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ124K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At36

namespace ClosedCusp.HighWheel.CommonWheel250At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ124K5 : List (ℕ×ℕ) := [(3632,598),(3665,603),(3700,608),(3744,614),(3792,622),(3862,630),(3894,635),(3924,641),(3962,646),(3976,651),(3995,652),(4026,658),(4036,660),(4052,663),(4074,667),(4106,671),(4156,676),(4207,685),(4254,692),(4310,698)]
theorem paidJ124K5 : PrimeHeightJob row job124 (job124.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K5 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K5.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K5
def capsJ124K6 : List (ℕ×ℕ) := [(3526,583),(3552,587),(3576,591),(3618,595),(3660,602),(3704,609),(3750,615),(3782,619),(3804,624),(3812,625),(3840,628),(3842,629),(3890,634),(3932,642),(3972,649),(4016,656),(4052,663),(4081,668)]
theorem paidJ124K6 : PrimeHeightJob row job124 (job124.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K6 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K6.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K6
def capsJ124K7 : List (ℕ×ℕ) := [(3428,569),(3444,571),(3458,574),(3504,577),(3532,584),(3566,589),(3618,595),(3648,600),(3666,603),(3668,604),(3684,607),(3710,610),(3714,611),(3736,613),(3744,614),(3786,620),(3827,627),(3882,633),(3932,642),(3970,648)]
theorem paidJ124K7 : PrimeHeightJob row job124 (job124.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K7 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K7.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K7
def capsJ124K8 : List (ℕ×ℕ) := [(3282,546),(3320,550),(3347,556),(3372,561),(3394,564),(3428,569),(3458,574),(3510,578),(3526,583),(3542,585),(3566,589),(3586,593),(3618,595),(3632,598),(3656,601),(3700,608),(3750,615),(3796,623),(3871,631)]
theorem paidJ124K8 : PrimeHeightJob row job124 (job124.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K8 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K8.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K8
def capsJ125K0 : List (ℕ×ℕ) := [(3260,542),(3290,548),(3334,553),(3360,560),(3398,565),(3444,571),(3456,573),(3500,576),(3526,583),(3558,588),(3586,593),(3632,598),(3674,605),(3700,608)]
theorem paidJ125K0 : PrimeHeightJob row job125 (job125.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K0 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K0.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K0
def capsJ125K1 : List (ℕ×ℕ) := [(3108,516),(3150,524),(3180,531),(3212,536),(3246,541),(3276,544),(3288,547),(3290,548),(3320,550),(3336,554),(3348,558),(3360,560),(3376,562),(3394,564),(3416,567),(3428,569),(3438,570),(3444,571),(3500,576),(3542,585),(3578,592),(3632,598),(3656,601)]
theorem paidJ125K1 : PrimeHeightJob row job125 (job125.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K1
def capsJ125K2 : List (ℕ×ℕ) := [(3014,504),(3066,510),(3116,518),(3150,524),(3156,527),(3178,531),(3182,532),(3204,534),(3212,536),(3222,538),(3246,541),(3258,542),(3278,545),(3282,546),(3312,549),(3324,551),(3336,554),(3348,558),(3354,559),(3360,560),(3376,562),(3400,565),(3428,569),(3458,574)]
theorem paidJ125K2 : PrimeHeightJob row job125 (job125.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K2
def capsJ125K3 : List (ℕ×ℕ) := [(2924,487),(2946,491),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3371,561)]
theorem paidJ125K3 : PrimeHeightJob row job125 (job125.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K3
def capsJ125K4 : List (ℕ×ℕ) := [(2774,467),(2802,471),(2828,476),(2874,481),(2928,488),(2948,492),(2982,496),(3010,503),(3034,506),(3084,512),(3131,520),(3156,527),(3182,532),(3210,535),(3246,541),(3276,544)]
theorem paidJ125K4 : PrimeHeightJob row job125 (job125.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K4 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K4.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K4
def capsJ125K5 : List (ℕ×ℕ) := [(2762,465),(2792,469),(2820,474),(2846,479),(2892,484),(2921,487),(2940,490),(2982,496),(3010,503),(3048,507),(3086,513),(3097,515)]
theorem paidJ125K5 : PrimeHeightJob row job125 (job125.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K5
def capsJ126K0 : List (ℕ×ℕ) := [(2630,445),(2650,450),(2686,454),(2716,459),(2762,465),(2792,469),(2816,473),(2840,478),(2880,482),(2910,486),(2934,489),(2982,496),(3048,507),(3102,515)]
theorem paidJ126K0 : PrimeHeightJob row job126 (job126.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K0
def capsJ126K1 : List (ℕ×ℕ) := [(2552,432),(2568,435),(2590,438),(2602,441),(2614,443),(2636,446),(2646,449),(2670,451),(2690,455),(2712,458),(2740,462),(2774,467),(2816,473),(2870,480),(2934,489)]
theorem paidJ126K1 : PrimeHeightJob row job126 (job126.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K1
end ClosedCusp.HighWheel.CommonWheel250At48

namespace ClosedCusp.HighWheel.CommonWheel250At48
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(124,5),(124,6),(124,7),(124,8),(125,0),(125,1),(125,2),(125,3),(125,4),(125,5),(126,0),(126,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K1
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
  subst pair
  have e : job126=b := Option.some.inj jb
  subst b
  change job126.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ126K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At48

namespace ClosedCusp.HighWheel.CommonWheel250At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ126K2 : List (ℕ×ℕ) := [(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2863,480)]
theorem paidJ126K2 : PrimeHeightJob row job126 (job126.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K2
def capsJ126K3 : List (ℕ×ℕ) := [(2352,399),(2376,403),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2780,468)]
theorem paidJ126K3 : PrimeHeightJob row job126 (job126.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K3
def capsJ126K4 : List (ℕ×ℕ) := [(2318,393),(2336,397),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2630,445)]
theorem paidJ126K4 : PrimeHeightJob row job126 (job126.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K4
def capsJ127K0 : List (ℕ×ℕ) := [(2226,381),(2246,383),(2274,387),(2310,391),(2342,398),(2376,403),(2430,409),(2476,418),(2502,426),(2536,431),(2582,436)]
theorem paidJ127K0 : PrimeHeightJob row job127 (job127.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K0
def capsJ127K1 : List (ℕ×ℕ) := [(2172,373),(2194,377),(2226,381),(2260,386),(2312,392),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2490,423)]
theorem paidJ127K1 : PrimeHeightJob row job127 (job127.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K1 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K1.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K1
def capsJ127K2 : List (ℕ×ℕ) := [(2120,365),(2148,369),(2172,373),(2198,378),(2246,383),(2284,388),(2326,395),(2370,402),(2410,408),(2440,411)]
theorem paidJ127K2 : PrimeHeightJob row job127 (job127.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K2
def capsJ127K3 : List (ℕ×ℕ) := [(1994,347),(2004,349),(2010,350),(2016,351),(2024,353),(2034,354),(2050,356),(2060,357),(2064,358),(2072,359),(2086,361),(2102,363),(2120,365),(2126,366),(2136,368),(2154,370),(2160,371),(2178,374),(2186,375),(2198,378),(2202,379),(2220,380),(2238,382),(2252,384),(2284,388),(2288,389),(2326,395),(2352,399)]
theorem paidJ127K3 : PrimeHeightJob row job127 (job127.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K3 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K3.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K3
def capsJ129K5 : List (ℕ×ℕ) := [(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257),(1500,262),(1526,265)]
theorem paidJ129K5 : PrimeHeightJob row job129 (job129.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K5
def capsJ130K0 : List (ℕ×ℕ) := [(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257),(1500,262),(1512,264)]
theorem paidJ130K0 : PrimeHeightJob row job130 (job130.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K0
def capsJ130K1 : List (ℕ×ℕ) := [(1304,228),(1322,231),(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257)]
theorem paidJ130K1 : PrimeHeightJob row job130 (job130.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K1
def capsJ130K2 : List (ℕ×ℕ) := [(1232,217),(1248,219),(1266,222),(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1412,247),(1436,250)]
theorem paidJ130K2 : PrimeHeightJob row job130 (job130.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K2
def capsJ130K3 : List (ℕ×ℕ) := [(1172,206),(1190,209),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237)]
theorem paidJ130K3 : PrimeHeightJob row job130 (job130.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K3
end ClosedCusp.HighWheel.CommonWheel250At60

namespace ClosedCusp.HighWheel.CommonWheel250At60
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(126,2),(126,3),(126,4),(127,0),(127,1),(127,2),(127,3),(129,5),(130,0),(130,1),(130,2),(130,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job127=b := Option.some.inj jb
    subst b
    change job127.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ127K2
  rcases hp with rfl | hp
  · have e : job127=b := Option.some.inj jb
    subst b
    change job127.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ127K3
  rcases hp with rfl | hp
  · have e : job129=b := Option.some.inj jb
    subst b
    change job129.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ129K5
  rcases hp with rfl | hp
  · have e : job130=b := Option.some.inj jb
    subst b
    change job130.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ130K0
  rcases hp with rfl | hp
  · have e : job130=b := Option.some.inj jb
    subst b
    change job130.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ130K1
  rcases hp with rfl | hp
  · have e : job130=b := Option.some.inj jb
    subst b
    change job130.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ130K2
  subst pair
  have e : job130=b := Option.some.inj jb
  subst b
  change job130.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ130K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At60

namespace ClosedCusp.HighWheel.CommonWheel250At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ130K4 : List (ℕ×ℕ) := [(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1284,225)]
theorem paidJ130K4 : PrimeHeightJob row job130 (job130.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K4
def capsJ131K0 : List (ℕ×ℕ) := [(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221)]
theorem paidJ131K0 : PrimeHeightJob row job131 (job131.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K0
def capsJ131K1 : List (ℕ×ℕ) := [(1106,195),(1116,197),(1124,199),(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1251,220)]
theorem paidJ131K1 : PrimeHeightJob row job131 (job131.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K1
def capsJ131K2 : List (ℕ×ℕ) := [(1046,186),(1056,188),(1068,189),(1080,191),(1098,194),(1116,197),(1130,200),(1148,203),(1172,206),(1194,210),(1218,214)]
theorem paidJ131K2 : PrimeHeightJob row job131 (job131.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K2
def capsJ131K3 : List (ℕ×ℕ) := [(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1151,204)]
theorem paidJ131K3 : PrimeHeightJob row job131 (job131.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K3
def capsJ131K4 : List (ℕ×ℕ) := [(966,172),(976,174),(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193)]
theorem paidJ131K4 : PrimeHeightJob row job131 (job131.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K4
def capsJ131K5 : List (ℕ×ℕ) := [(960,171),(968,173),(980,175),(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1064,189)]
theorem paidJ131K5 : PrimeHeightJob row job131 (job131.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K5
def capsJ132K0 : List (ℕ×ℕ) := [(942,169),(960,171),(980,175),(998,178),(1020,182),(1046,186),(1050,187)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(886,160),(890,161),(900,162),(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1034,185)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
def capsJ132K2 : List (ℕ×ℕ) := [(842,153),(848,154),(852,155),(860,156),(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(976,174)]
theorem paidJ132K2 : PrimeHeightJob row job132 (job132.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K2
def capsJ132K3 : List (ℕ×ℕ) := [(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(923,166)]
theorem paidJ132K3 : PrimeHeightJob row job132 (job132.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K3
def capsJ132K4 : List (ℕ×ℕ) := [(806,146),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(898,162)]
theorem paidJ132K4 : PrimeHeightJob row job132 (job132.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K4
end ClosedCusp.HighWheel.CommonWheel250At72

namespace ClosedCusp.HighWheel.CommonWheel250At72
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(130,4),(131,0),(131,1),(131,2),(131,3),(131,4),(131,5),(132,0),(132,1),(132,2),(132,3),(132,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K4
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
  subst pair
  have e : job132=b := Option.some.inj jb
  subst b
  change job132.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ132K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At72

namespace ClosedCusp.HighWheel.CommonWheel250At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ133K0 : List (ℕ×ℕ) := [(806,146),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160)]
theorem paidJ133K0 : PrimeHeightJob row job133 (job133.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K0
def capsJ133K1 : List (ℕ×ℕ) := [(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(876,159)]
theorem paidJ133K1 : PrimeHeightJob row job133 (job133.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K1
def capsJ133K2 : List (ℕ×ℕ) := [(714,131),(720,132),(726,133),(732,134),(738,135),(744,136),(750,137),(762,139),(770,141),(776,142),(788,143),(806,146),(816,149),(827,151)]
theorem paidJ133K2 : PrimeHeightJob row job133 (job133.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K2
def capsJ133K3 : List (ℕ×ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(784,143)]
theorem paidJ133K3 : PrimeHeightJob row job133 (job133.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K3
def capsJ133K4 : List (ℕ×ℕ) := [(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(762,139)]
theorem paidJ133K4 : PrimeHeightJob row job133 (job133.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K4
def capsJ133K5 : List (ℕ×ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(744,136)]
theorem paidJ133K5 : PrimeHeightJob row job133 (job133.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K5
def capsJ134K0 : List (ℕ×ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135)]
theorem paidJ134K0 : PrimeHeightJob row job134 (job134.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K0
def capsJ134K1 : List (ℕ×ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(702,129)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ134K2 : List (ℕ×ℕ) := [(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(664,124)]
theorem paidJ134K2 : PrimeHeightJob row job134 (job134.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K2
def capsJ134K3 : List (ℕ×ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(634,117),(648,119)]
theorem paidJ134K3 : PrimeHeightJob row job134 (job134.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K3
def capsJ134K4 : List (ℕ×ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116)]
theorem paidJ134K4 : PrimeHeightJob row job134 (job134.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K4
def capsJ135K0 : List (ℕ×ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(612,114)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
end ClosedCusp.HighWheel.CommonWheel250At84

namespace ClosedCusp.HighWheel.CommonWheel250At84
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(133,0),(133,1),(133,2),(133,3),(133,4),(133,5),(134,0),(134,1),(134,2),(134,3),(134,4),(135,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job133=b := Option.some.inj jb
    subst b
    change job133.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ133K5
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
  subst pair
  have e : job135=b := Option.some.inj jb
  subst b
  change job135.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ135K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At84

namespace ClosedCusp.HighWheel.CommonWheel250At96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ135K1 : List (ℕ×ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(596,111)]
theorem paidJ135K1 : PrimeHeightJob row job135 (job135.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K1
def capsJ135K2 : List (ℕ×ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(564,106)]
theorem paidJ135K2 : PrimeHeightJob row job135 (job135.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K2
def capsJ135K3 : List (ℕ×ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(552,103)]
theorem paidJ135K3 : PrimeHeightJob row job135 (job135.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K3
def capsJ135K4 : List (ℕ×ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(534,100)]
theorem paidJ135K4 : PrimeHeightJob row job135 (job135.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K4
def capsJ136K0 : List (ℕ×ℕ) := [(462,88),(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(514,97)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ136K1 : List (ℕ×ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(504,94)]
theorem paidJ136K1 : PrimeHeightJob row job136 (job136.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K1
def capsJ136K2 : List (ℕ×ℕ) := [(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91)]
theorem paidJ136K2 : PrimeHeightJob row job136 (job136.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K2
def capsJ136K3 : List (ℕ×ℕ) := [(422,80),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89)]
theorem paidJ136K3 : PrimeHeightJob row job136 (job136.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K3
def capsJ136K4 : List (ℕ×ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(452,87)]
theorem paidJ136K4 : PrimeHeightJob row job136 (job136.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K4
def capsJ136K5 : List (ℕ×ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82)]
theorem paidJ136K5 : PrimeHeightJob row job136 (job136.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K5
def capsJ137K0 : List (ℕ×ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ137K1 : List (ℕ×ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ137K1 : PrimeHeightJob row job137 (job137.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K1
end ClosedCusp.HighWheel.CommonWheel250At96

namespace ClosedCusp.HighWheel.CommonWheel250At96
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(135,1),(135,2),(135,3),(135,4),(136,0),(136,1),(136,2),(136,3),(136,4),(136,5),(137,0),(137,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job136=b := Option.some.inj jb
    subst b
    change job136.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ136K1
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
  subst pair
  have e : job137=b := Option.some.inj jb
  subst b
  change job137.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ137K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At96

namespace ClosedCusp.HighWheel.CommonWheel250At108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ137K2 : List (ℕ×ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(394,76)]
theorem paidJ137K2 : PrimeHeightJob row job137 (job137.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K2
def capsJ137K3 : List (ℕ×ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(385,74)]
theorem paidJ137K3 : PrimeHeightJob row job137 (job137.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K3
def capsJ137K4 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(363,70)]
theorem paidJ137K4 : PrimeHeightJob row job137 (job137.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K4
def capsJ138K0 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(362,69)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
def capsJ138K1 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66)]
theorem paidJ138K1 : PrimeHeightJob row job138 (job138.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K1
def capsJ138K2 : List (ℕ×ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(334,65)]
theorem paidJ138K2 : PrimeHeightJob row job138 (job138.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K2
def capsJ138K3 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(329,64)]
theorem paidJ138K3 : PrimeHeightJob row job138 (job138.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K3
def capsJ138K4 : List (ℕ×ℕ) := [(278,56),(288,57),(300,59),(307,61)]
theorem paidJ138K4 : PrimeHeightJob row job138 (job138.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K4
def capsJ139K0 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(300,59)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ139K1 : List (ℕ×ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(294,58)]
theorem paidJ139K1 : PrimeHeightJob row job139 (job139.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K1
def capsJ139K2 : List (ℕ×ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(285,57)]
theorem paidJ139K2 : PrimeHeightJob row job139 (job139.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K2
def capsJ139K3 : List (ℕ×ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(275,56)]
theorem paidJ139K3 : PrimeHeightJob row job139 (job139.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K3
end ClosedCusp.HighWheel.CommonWheel250At108

namespace ClosedCusp.HighWheel.CommonWheel250At108
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(137,2),(137,3),(137,4),(138,0),(138,1),(138,2),(138,3),(138,4),(139,0),(139,1),(139,2),(139,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job138=b := Option.some.inj jb
    subst b
    change job138.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ138K2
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
  subst pair
  have e : job139=b := Option.some.inj jb
  subst b
  change job139.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ139K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At108

namespace ClosedCusp.HighWheel.CommonWheel250At120
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ139K4 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(263,53)]
theorem paidJ139K4 : PrimeHeightJob row job139 (job139.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K4
def capsJ140K0 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ140K1 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(247,51)]
theorem paidJ140K1 : PrimeHeightJob row job140 (job140.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K1
def capsJ140K2 : List (ℕ×ℕ) := [(218,46),(230,47),(240,48)]
theorem paidJ140K2 : PrimeHeightJob row job140 (job140.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K2
def capsJ140K3 : List (ℕ×ℕ) := [(210,43),(216,45),(218,46),(230,47),(237,48)]
theorem paidJ140K3 : PrimeHeightJob row job140 (job140.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K3
def capsJ140K4 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(222,47)]
theorem paidJ140K4 : PrimeHeightJob row job140 (job140.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K4
def capsJ140K5 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43)]
theorem paidJ140K5 : PrimeHeightJob row job140 (job140.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K5
def capsJ141K0 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(205,43)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ141K2 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(198,42)]
theorem paidJ141K2 : PrimeHeightJob row job141 (job141.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K2
def capsJ141K3 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38),(188,40)]
theorem paidJ141K3 : PrimeHeightJob row job141 (job141.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K3
def capsJ141K4 : List (ℕ×ℕ) := [(162,35),(168,36),(176,37),(179,38)]
theorem paidJ141K4 : PrimeHeightJob row job141 (job141.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K4
end ClosedCusp.HighWheel.CommonWheel250At120

namespace ClosedCusp.HighWheel.CommonWheel250At120
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(139,4),(140,0),(140,1),(140,2),(140,3),(140,4),(140,5),(141,0),(141,1),(141,2),(141,3),(141,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K4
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
  subst pair
  have e : job141=b := Option.some.inj jb
  subst b
  change job141.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ141K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At120

namespace ClosedCusp.HighWheel.CommonWheel250At132
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ142K0 : List (ℕ×ℕ) := [(162,35),(168,36),(175,37)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ142K1 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(173,37)]
theorem paidJ142K1 : PrimeHeightJob row job142 (job142.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K1
def capsJ142K2 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36)]
theorem paidJ142K2 : PrimeHeightJob row job142 (job142.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K2
def capsJ142K3 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33),(158,34),(161,35)]
theorem paidJ142K3 : PrimeHeightJob row job142 (job142.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K3
def capsJ142K4 : List (ℕ×ℕ) := [(140,30),(146,31),(151,32)]
theorem paidJ142K4 : PrimeHeightJob row job142 (job142.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K4
def capsJ142K5 : List (ℕ×ℕ) := [(140,30),(146,31),(147,32)]
theorem paidJ142K5 : PrimeHeightJob row job142 (job142.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K5
def capsJ143K0 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30),(143,31)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ143K2 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28),(135,29)]
theorem paidJ143K2 : PrimeHeightJob row job143 (job143.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K2
def capsJ143K3 : List (ℕ×ℕ) := [(120,26),(126,27),(128,28)]
theorem paidJ143K3 : PrimeHeightJob row job143 (job143.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K3
def capsJ143K4 : List (ℕ×ℕ) := [(114,25),(120,26),(124,27)]
theorem paidJ143K4 : PrimeHeightJob row job143 (job143.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K4
def capsJ144K0 : List (ℕ×ℕ) := [(114,25),(120,26),(122,27)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
end ClosedCusp.HighWheel.CommonWheel250At132

namespace ClosedCusp.HighWheel.CommonWheel250At132
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(142,0),(142,1),(142,2),(142,3),(142,4),(142,5),(143,0),(143,1),(143,2),(143,3),(143,4),(144,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K5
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
  subst pair
  have e : job144=b := Option.some.inj jb
  subst b
  change job144.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ144K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At132

namespace ClosedCusp.HighWheel.CommonWheel250At144
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ144K1 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(121,27)]
theorem paidJ144K1 : PrimeHeightJob row job144 (job144.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K1
def capsJ144K2 : List (ℕ×ℕ) := [(110,24),(114,25)]
theorem paidJ144K2 : PrimeHeightJob row job144 (job144.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K2
def capsJ144K3 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ144K3 : PrimeHeightJob row job144 (job144.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K3
def capsJ144K4 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ144K4 : PrimeHeightJob row job144 (job144.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K4
def capsJ144K5 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ144K5 : PrimeHeightJob row job144 (job144.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K5
def capsJ145K0 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ145K2 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem paidJ145K2 : PrimeHeightJob row job145 (job145.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl (.slab .leaf .leaf)
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K2
def capsJ156K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ156K4 : PrimeHeightJob row job156 (job156.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K4
def capsJ157K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K0 : PrimeHeightJob row job157 (job157.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K0
def capsJ157K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K1 : PrimeHeightJob row job157 (job157.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K1
def capsJ157K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K2 : PrimeHeightJob row job157 (job157.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K2
end ClosedCusp.HighWheel.CommonWheel250At144

namespace ClosedCusp.HighWheel.CommonWheel250At144
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(144,1),(144,2),(144,3),(144,4),(144,5),(145,0),(145,1),(145,2),(156,4),(157,0),(157,1),(157,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K0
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
  · have e : job156=b := Option.some.inj jb
    subst b
    change job156.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ156K4
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K0
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K1
  subst pair
  have e : job157=b := Option.some.inj jb
  subst b
  change job157.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ157K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At144

namespace ClosedCusp.HighWheel.CommonWheel250At156
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row250
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ157K3 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K3 : PrimeHeightJob row job157 (job157.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K3
def capsJ157K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K4 : PrimeHeightJob row job157 (job157.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2 254 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K4
end ClosedCusp.HighWheel.CommonWheel250At156

namespace ClosedCusp.HighWheel.CommonWheel250At156
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(157,3),(157,4)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K3
  subst pair
  have e : job157=b := Option.some.inj jb
  subst b
  change job157.block.steps[4]?=some s at st
  simpa only [st,Option.getD_some] using paidJ157K4
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel250At156

namespace ClosedCusp.CommonWheel250All
open LegendreP2.Skeleton ActualS8Row250
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel250At0.indices, HighWheel.CommonWheel250At12.indices, HighWheel.CommonWheel250At24.indices, HighWheel.CommonWheel250At36.indices, HighWheel.CommonWheel250At48.indices, HighWheel.CommonWheel250At60.indices, HighWheel.CommonWheel250At72.indices, HighWheel.CommonWheel250At84.indices, HighWheel.CommonWheel250At96.indices, HighWheel.CommonWheel250At108.indices, HighWheel.CommonWheel250At120.indices, HighWheel.CommonWheel250At132.indices, HighWheel.CommonWheel250At144.indices, HighWheel.CommonWheel250At156.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At72.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At84.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At96.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At108.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At120.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At132.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel250At144.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel250At156.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel250All
