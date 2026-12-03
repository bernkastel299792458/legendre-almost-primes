import SmoothPrices.S8Mid184B32Wheel0
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2092 : List (ℕ×ℕ) := [(3312,549),(3336,553),(3346,555),(3348,557),(3354,558),(3368,560),(3372,561),(3376,562),(3390,563),(3394,564),(3410,566),(3416,567),(3422,568),(3428,569),(3438,570),(3444,571),(3446,572),(3456,573),(3458,574),(3462,575),(3500,576),(3504,577),(3510,578),(3512,579),(3516,580),(3518,581),(3526,582),(3532,583),(3540,584),(3542,585),(3546,586),(3570,588),(3572,589),(3574,590),(3576,590),(3578,591),(3602,592),(3606,593),(3618,594),(3620,595),(3630,596),(3632,597),(3642,599),(3656,601),(3660,602),(3662,603),(3666,603),(3668,604),(3674,605),(3680,606),(3686,607),(3690,608),(3700,608),(3704,609),(3710,610),(3714,611),(3720,612),(3730,612),(3736,613),(3744,614),(3750,615),(3752,616),(3766,617),(3780,618),(3782,619),(3786,620),(3788,621),(3792,622),(3796,623),(3804,624),(3810,625),(3812,625),(3834,627),(3840,628),(3842,629),(3870,630),(3872,631),(3882,633),(3890,634),(3904,636),(3916,639),(3920,640),(3936,643),(3966,647),(3968,648)]
def step2092 := priorityStep (395000980500000000000000523/450144000000000000000000000) (263528647500000000000000349/300096000000000000000000000) 1106010112484000000 352787000000 738942169000000
theorem paid2092 : PrimeHeightJob row job step2092 := by
  have table : p67.wheel.CapTable box2092 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [713,718,720,721,722,725,726,727,730,731,733,736,737,738,739,742,743,744,745,746,751,752,753,754,755,756,758,759,760,761,762,765,766,767,768,769,770,771,773,774,775,776,778,779,780,781,782,783,784,785,786,787,789,790,791,792,793,795,796,798,799,800,801,803,804,805,806,807,808,809,810,811,813,814,815,818,819,821,822,825,828,829,833,838,839] = box2092 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2092 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2092 : step2092∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[583]?=some step2092 from rfl)
def box2094 : List (ℕ×ℕ) := [(3130,520),(3140,523),(3158,527),(3162,528),(3170,529),(3176,530),(3182,532),(3186,533),(3204,534),(3212,536),(3224,538),(3236,539),(3240,540),(3254,541),(3260,542),(3276,544),(3278,545),(3282,546),(3288,547),(3290,548),(3304,549),(3312,549),(3324,551),(3332,552),(3336,553),(3342,554),(3346,555),(3348,557),(3354,558),(3358,559),(3360,559),(3372,561),(3376,562),(3384,563),(3390,563),(3394,564),(3400,565),(3410,566),(3412,567),(3416,567),(3422,568),(3428,569),(3438,570),(3440,571),(3444,571),(3446,572),(3456,573),(3458,574),(3462,575),(3466,576),(3494,576),(3500,576),(3510,578),(3512,579),(3522,582),(3526,582),(3532,583),(3542,585),(3546,586),(3550,587),(3558,587),(3570,588),(3572,589),(3578,591),(3602,592),(3608,594),(3618,594),(3620,595),(3636,599),(3642,599),(3656,601),(3660,602),(3666,603),(3680,606),(3694,608),(3700,608),(3724,612)]
def step2094 := priorityStep (263528647500000000000000349/300096000000000000000000000) (98896240500000000000000131/112536000000000000000000000) 1103701821249000000 352006000000 738396537000000
theorem paid2094 : PrimeHeightJob row job step2094 := by
  have table : p67.wheel.CapTable box2094 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [677,680,685,686,687,688,690,691,692,695,697,700,701,702,704,706,707,708,709,710,711,713,715,716,718,719,720,721,722,723,724,726,727,728,730,731,732,733,734,736,737,738,739,740,742,743,744,745,746,747,749,751,753,754,757,758,759,761,762,763,764,765,766,769,770,772,773,774,777,778,779,780,782,785,788,789,794] = box2094 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2094 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2094 : step2094∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[584]?=some step2094 from rfl)
def box2096 : List (ℕ×ℕ) := [(2946,491),(2960,494),(2986,497),(2994,499),(3000,500),(3018,504),(3030,505),(3048,507),(3054,508),(3066,510),(3072,511),(3086,513),(3102,515),(3106,516),(3110,517),(3116,518),(3130,520),(3136,522),(3140,523),(3150,524),(3152,525),(3154,526),(3156,526),(3158,527),(3162,528),(3170,529),(3176,530),(3180,531),(3182,532),(3186,533),(3204,534),(3206,535),(3212,536),(3216,537),(3224,538),(3230,539),(3236,539),(3240,540),(3254,541),(3256,542),(3260,542),(3270,543),(3276,544),(3278,545),(3282,546),(3288,547),(3290,548),(3308,549),(3312,549),(3320,550),(3324,551),(3332,552),(3334,553),(3336,553),(3346,555),(3348,557),(3354,558),(3360,559),(3368,560),(3372,561),(3376,562),(3388,563),(3390,563),(3394,564),(3410,566),(3414,567),(3416,567),(3422,568),(3428,569),(3442,571),(3444,571),(3446,572),(3462,575),(3468,576),(3496,576)]
def step2096 := priorityStep (98896240500000000000000131/112536000000000000000000000) (791753905500000000000001049/900288000000000000000000000) 1098511713685000000 351227000000 737851710000000
theorem paid2096 : PrimeHeightJob row job step2096 := by
  have table : p67.wheel.CapTable box2096 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [647,648,652,655,656,660,661,664,665,667,668,671,672,673,675,676,677,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,695,696,697,698,700,701,702,703,704,705,706,707,708,709,710,712,713,714,715,716,717,718,720,721,722,724,725,726,727,729,730,731,733,735,736,737,738,741,742,743,746,748,750] = box2096 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2096 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2096 : step2096∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[585]?=some step2096 from rfl)
def box2098 : List (ℕ×ℕ) := [(2740,462),(2772,466),(2792,469),(2802,471),(2808,472),(2820,474),(2826,475),(2828,476),(2840,478),(2846,479),(2870,480),(2874,481),(2880,482),(2882,483),(2906,485),(2918,486),(2924,487),(2928,488),(2934,489),(2942,491),(2946,491),(2960,494),(2964,495),(2972,495),(2982,496),(2986,497),(2988,498),(2990,498),(2994,499),(3000,500),(3002,502),(3010,503),(3012,504),(3018,504),(3030,505),(3034,506),(3038,506),(3048,507),(3054,508),(3058,510),(3066,510),(3072,511),(3082,512),(3084,512),(3086,513),(3106,516),(3108,516),(3110,517),(3116,518),(3130,520),(3132,522),(3140,523),(3150,524),(3152,525),(3156,526),(3158,527),(3162,528),(3176,530),(3180,531),(3182,532),(3186,533),(3204,534),(3206,535),(3210,535),(3216,537),(3232,539),(3236,539),(3256,542),(3260,542),(3282,546)]
def step2098 := priorityStep (791753905500000000000001049/900288000000000000000000000) (5282252580000000000000007/6001920000000000000000000) 1091278086897000000 350451000000 737307686000000
theorem paid2098 : PrimeHeightJob row job step2098 := by
  have table : p67.wheel.CapTable box2098 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [607,613,618,620,623,625,626,627,629,630,633,635,636,637,640,641,642,643,644,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,673,674,675,676,677,678,680,681,682,684,685,686,688,689,690,691,692,693,694,696,699,700,703,704,708] = box2098 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2098 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2098 : step2098∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[586]?=some step2098 from rfl)
def box2100 : List (ℕ×ℕ) := [(2586,437),(2598,440),(2614,442),(2618,443),(2630,445),(2636,446),(2640,447),(2646,448),(2660,449),(2670,450),(2674,451),(2684,453),(2686,454),(2690,455),(2694,456),(2706,457),(2712,458),(2716,459),(2722,460),(2736,461),(2740,462),(2742,463),(2746,463),(2750,464),(2762,465),(2764,466),(2772,466),(2774,467),(2786,469),(2792,469),(2798,470),(2806,472),(2808,472),(2816,473),(2820,474),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2850,480),(2870,480),(2872,481),(2874,481),(2880,482),(2882,483),(2892,484),(2896,485),(2906,485),(2918,486),(2928,488),(2934,489),(2940,490),(2946,491),(2960,494),(2964,495),(2972,495),(2986,497),(2990,498),(2994,499),(3000,500),(3010,503),(3030,505),(3034,506),(3048,507),(3058,510),(3082,512)]
def step2100 := priorityStep (5282252580000000000000007/6001920000000000000000000) (792921868500000000000001051/900288000000000000000000000) 1085833899007000000 349676000000 736764464000000
theorem paid2100 : PrimeHeightJob row job step2100 := by
  have table : p67.wheel.CapTable box2100 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [574,578,580,582,584,586,587,588,591,592,593,596,597,598,599,601,602,603,605,606,607,608,609,610,611,612,613,614,617,618,619,622,623,624,625,626,627,628,629,630,632,633,634,635,636,637,638,639,640,641,643,644,645,647,648,649,650,652,654,655,656,658,661,662,664,666,669] = box2100 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2100 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2100 : step2100∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[587]?=some step2100 from rfl)
def box2102 : List (ℕ×ℕ) := [(2450,413),(2462,416),(2480,419),(2484,422),(2490,423),(2492,424),(2502,426),(2512,427),(2526,428),(2528,429),(2532,430),(2536,431),(2552,432),(2556,433),(2562,434),(2568,435),(2576,436),(2582,436),(2586,437),(2594,439),(2596,440),(2598,440),(2604,441),(2614,442),(2616,443),(2622,444),(2630,445),(2636,446),(2640,447),(2646,448),(2658,449),(2660,449),(2670,450),(2674,451),(2678,452),(2680,452),(2686,454),(2690,455),(2694,456),(2698,457),(2706,457),(2712,458),(2716,459),(2720,460),(2722,460),(2736,461),(2740,462),(2746,463),(2750,464),(2762,465),(2772,466),(2774,467),(2780,468),(2784,469),(2792,469),(2798,470),(2802,471),(2804,472),(2808,472),(2820,474),(2826,475),(2828,476),(2840,478),(2846,479),(2848,480),(2870,480),(2874,481),(2892,484)]
def step2102 := priorityStep (792921868500000000000001051/900288000000000000000000000) (198376462500000000000000263/225072000000000000000000000) 1083248046958000000 348904000000 736222042000000
theorem paid2102 : PrimeHeightJob row job step2102 := by
  have table : p67.wheel.CapTable box2102 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [541,544,549,551,552,553,555,557,559,560,562,564,566,568,569,570,572,573,574,576,577,578,579,580,581,583,584,586,587,588,590,591,592,593,594,595,597,598,599,600,601,602,603,604,605,606,607,609,610,611,613,614,615,616,618,619,620,621,623,625,626,627,629,630,631,633,635,638] = box2102 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2102 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2102 : step2102∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[588]?=some step2102 from rfl)
def box2104 : List (ℕ×ℕ) := [(2296,390),(2318,393),(2326,395),(2336,397),(2342,398),(2360,400),(2366,401),(2376,403),(2380,404),(2402,406),(2406,407),(2410,408),(2422,409),(2430,409),(2436,410),(2440,411),(2450,413),(2454,414),(2458,416),(2466,417),(2476,418),(2478,419),(2480,419),(2482,420),(2484,422),(2490,423),(2492,424),(2496,425),(2502,426),(2512,427),(2516,428),(2526,428),(2528,429),(2532,430),(2534,431),(2536,431),(2552,432),(2554,433),(2556,433),(2568,435),(2574,436),(2582,436),(2586,437),(2590,438),(2594,439),(2598,440),(2604,441),(2614,442),(2622,444),(2630,445),(2634,446),(2640,447),(2646,448),(2654,449),(2670,450),(2674,451),(2690,455),(2694,456),(2712,458),(2716,459)]
def step2104 := priorityStep (198376462500000000000000263/225072000000000000000000000) (29410734500000000000000039/33344000000000000000000000) 1077395426204000000 348135000000 735680417000000
theorem paid2104 : PrimeHeightJob row job step2104 := by
  have table : p67.wheel.CapTable box2104 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [509,513,515,517,519,523,525,526,527,532,533,534,536,537,538,539,541,542,543,545,547,548,549,550,551,552,553,554,555,557,558,559,560,562,563,564,566,567,568,570,571,573,574,575,576,578,579,580,583,584,585,587,588,589,592,593,598,599,602,603] = box2104 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2104 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2104 : step2104∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[589]?=some step2104 from rfl)
def box2106 : List (ℕ×ℕ) := [(2132,367),(2148,369),(2154,370),(2168,372),(2172,373),(2186,375),(2190,376),(2194,377),(2198,378),(2216,379),(2220,380),(2238,382),(2246,383),(2252,384),(2256,385),(2270,386),(2274,387),(2276,388),(2284,388),(2288,389),(2292,390),(2296,390),(2310,391),(2316,392),(2318,393),(2322,394),(2326,395),(2328,396),(2336,397),(2346,399),(2352,399),(2360,400),(2364,401),(2366,401),(2376,403),(2380,404),(2382,405),(2386,405),(2400,406),(2402,406),(2406,407),(2418,409),(2430,409),(2436,410),(2440,411),(2444,412),(2454,414),(2462,416),(2466,417),(2474,418),(2476,418),(2482,420),(2484,422),(2492,424),(2496,425),(2502,426),(2510,427),(2512,427),(2528,429),(2530,430),(2536,431),(2550,432)]
def step2106 := priorityStep (29410734500000000000000039/33344000000000000000000000) (397336906500000000000000527/450144000000000000000000000) 1068994694922000000 347367000000 735139590000000
theorem paid2106 : PrimeHeightJob row job step2106 := by
  have table : p67.wheel.CapTable box2106 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [474,477,478,481,483,486,487,488,490,493,494,498,499,500,502,503,504,505,506,507,508,509,511,512,513,514,515,516,517,520,521,523,524,525,526,527,528,529,531,532,533,535,537,538,539,540,542,544,545,546,547,550,551,553,554,555,556,557,560,561,564,565] = box2106 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2106 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2106 : step2106∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[590]?=some step2106 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2108 : List (ℕ×ℕ) := [(2010,349),(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2056,356),(2064,358),(2072,359),(2076,360),(2100,362),(2102,363),(2120,365),(2130,366),(2132,367),(2136,368),(2138,369),(2154,370),(2162,371),(2168,372),(2170,373),(2178,374),(2186,375),(2190,376),(2194,377),(2198,378),(2204,379),(2216,379),(2220,380),(2226,381),(2236,382),(2238,382),(2246,383),(2252,384),(2254,385),(2256,385),(2270,386),(2284,388),(2288,389),(2304,391),(2310,391),(2316,392),(2322,394),(2326,395),(2340,398),(2358,400),(2360,400),(2376,403),(2394,406)]
def step2108 := priorityStep (397336906500000000000000527/450144000000000000000000000) (159051558900000000000000211/180057600000000000000000000) 1069313134509000000 346602000000 734599556000000
theorem paid2108 : PrimeHeightJob row job step2108 := by
  have table : p67.wheel.CapTable box2108 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [445,447,449,450,452,453,457,460,462,463,468,469,472,473,474,475,476,478,479,481,482,484,486,487,488,490,491,493,494,495,497,498,499,500,501,502,503,506,507,510,511,512,514,515,518,522,523,526,530] = box2108 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2108 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2108 : step2108∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[591]?=some step2108 from rfl)
def box2110 : List (ℕ×ℕ) := [(1896,331),(1920,333),(1932,335),(1940,337),(1958,339),(1962,340),(1966,341),(1974,342),(1986,344),(1988,345),(1992,346),(2000,347),(2004,348),(2008,349),(2010,349),(2012,350),(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2040,356),(2054,356),(2056,356),(2060,357),(2064,358),(2070,359),(2072,359),(2076,360),(2086,361),(2090,361),(2100,362),(2102,363),(2116,364),(2130,366),(2132,367),(2136,368),(2148,369),(2162,371),(2164,372),(2168,372),(2178,374),(2180,375),(2190,376),(2194,377),(2196,378),(2214,379),(2226,381),(2230,382),(2238,382),(2246,383)]
def step2110 := priorityStep (159051558900000000000000211/180057600000000000000000000) (8290018500000000000000011/9378000000000000000000000) 1067782620930000000 345839000000 734060316000000
theorem paid2110 : PrimeHeightJob row job step2110 := by
  have table : p67.wheel.CapTable box2110 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [419,424,428,430,433,434,435,436,438,439,440,441,443,444,445,446,447,449,450,452,453,454,456,457,458,460,461,462,463,465,466,468,469,471,473,474,475,477,479,480,481,484,485,487,488,489,492,495,496,498,499] = box2110 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2110 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2110 : step2110∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[592]?=some step2110 from rfl)
def box2112 : List (ℕ×ℕ) := [(1782,312),(1802,314),(1812,316),(1820,318),(1824,319),(1830,320),(1832,321),(1850,322),(1858,323),(1862,324),(1866,325),(1872,326),(1876,327),(1882,328),(1888,329),(1890,329),(1892,330),(1896,331),(1898,332),(1902,333),(1916,333),(1920,333),(1928,334),(1930,335),(1932,335),(1940,337),(1944,338),(1958,339),(1962,340),(1966,341),(1974,342),(1980,343),(1986,344),(1988,345),(1992,346),(2000,347),(2002,348),(2004,348),(2010,349),(2012,350),(2016,351),(2018,352),(2020,352),(2024,353),(2032,354),(2034,354),(2036,355),(2048,356),(2056,356),(2060,357),(2062,358),(2072,359),(2076,360),(2078,361),(2094,362),(2100,362),(2110,364)]
def step2112 := priorityStep (8290018500000000000000011/9378000000000000000000000) (796425757500000000000001057/900288000000000000000000000) 1061324534763000000 345078000000 733521867000000
theorem paid2112 : PrimeHeightJob row job step2112 := by
  have table : p67.wheel.CapTable box2112 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [389,393,395,399,400,402,403,406,408,409,410,412,413,414,415,416,417,419,420,421,423,424,426,427,428,430,431,433,434,435,436,437,438,439,440,441,442,443,445,446,447,448,449,450,451,452,453,455,457,458,459,462,463,464,467,468,470] = box2112 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2112 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2112 : step2112∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[593]?=some step2112 from rfl)
def box2114 : List (ℕ×ℕ) := [(1688,295),(1696,297),(1706,299),(1726,301),(1740,303),(1742,304),(1750,305),(1760,307),(1764,308),(1770,309),(1772,310),(1774,311),(1776,311),(1782,312),(1786,313),(1800,313),(1802,314),(1806,315),(1812,316),(1814,317),(1820,318),(1824,319),(1826,320),(1830,320),(1832,321),(1840,322),(1850,322),(1854,323),(1858,323),(1862,324),(1868,326),(1872,326),(1876,327),(1882,328),(1892,330),(1894,331),(1896,331),(1898,332),(1908,333),(1920,333),(1922,334),(1928,334),(1932,335),(1936,336),(1944,338),(1952,339),(1958,339),(1966,341),(1980,343)]
def step2114 := priorityStep (796425757500000000000001057/900288000000000000000000000) (398504869500000000000000529/450144000000000000000000000) 1057667604901000000 344320000000 732984207000000
theorem paid2114 : PrimeHeightJob row job step2114 := by
  have table : p67.wheel.CapTable box2114 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [361,363,366,371,375,376,378,381,382,384,385,386,387,389,390,392,393,394,395,396,399,400,401,402,403,404,406,407,408,409,411,412,413,414,417,418,419,420,422,424,425,426,428,429,431,432,433,435,437] = box2114 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2114 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2114 : step2114∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[594]?=some step2114 from rfl)
def box2116 : List (ℕ×ℕ) := [(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1614,285),(1626,286),(1630,287),(1644,288),(1650,289),(1652,290),(1662,291),(1666,292),(1672,292),(1680,293),(1682,294),(1688,295),(1692,296),(1696,297),(1700,298),(1704,299),(1706,299),(1716,300),(1722,300),(1726,301),(1728,302),(1730,302),(1740,303),(1742,304),(1750,305),(1754,306),(1756,306),(1760,307),(1764,308),(1766,309),(1770,309),(1772,310),(1776,311),(1780,312),(1782,312),(1792,313),(1800,313),(1802,314),(1806,315),(1816,317),(1818,318),(1820,318),(1830,320),(1832,321),(1846,322),(1850,322),(1858,323)]
def step2116 := priorityStep (398504869500000000000000529/450144000000000000000000000) (265864573500000000000000353/300096000000000000000000000) 1047584656900000000 343563000000 732447334000000
theorem paid2116 : PrimeHeightJob row job step2116 := by
  have table : p67.wheel.CapTable box2116 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [330,332,334,335,336,339,341,343,346,347,350,352,353,355,356,357,358,359,361,362,363,364,365,366,368,370,371,372,373,375,376,378,379,380,381,382,383,384,385,387,388,389,391,392,393,394,397,398,399,402,403,405,406,408] = box2116 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2116 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2116 : step2116∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[595]?=some step2116 from rfl)
def box2118 : List (ℕ×ℕ) := [(1500,262),(1512,264),(1530,266),(1534,267),(1538,272),(1546,274),(1552,275),(1562,276),(1566,277),(1568,278),(1572,279),(1578,280),(1580,280),(1584,281),(1590,282),(1600,283),(1602,283),(1606,284),(1612,285),(1614,285),(1624,286),(1626,286),(1630,287),(1636,288),(1644,288),(1648,289),(1650,289),(1652,290),(1660,291),(1662,291),(1672,292),(1680,293),(1682,294),(1684,295),(1688,295),(1696,297),(1700,298),(1706,299),(1708,300),(1720,300),(1726,301),(1730,302),(1732,303),(1746,305)]
def step2118 := priorityStep (265864573500000000000000353/300096000000000000000000000) (39908885100000000000000053/45014400000000000000000000) 1042418828114000000 342809000000 731911248000000
theorem paid2118 : PrimeHeightJob row job step2118 := by
  have table : p67.wheel.CapTable box2118 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [313,316,319,320,322,324,326,328,329,330,332,333,334,335,336,338,339,341,342,343,345,346,347,348,350,351,352,353,354,355,357,358,359,360,361,363,364,366,367,369,371,373,374,377] = box2118 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2118 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2118 : step2118∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[596]?=some step2118 from rfl)
def box2120 : List (ℕ×ℕ) := [(1422,248),(1430,249),(1442,251),(1448,252),(1460,254),(1472,255),(1482,257),(1486,258),(1490,260),(1494,261),(1496,261),(1500,262),(1502,263),(1504,264),(1512,264),(1514,265),(1526,265),(1530,266),(1534,267),(1536,272),(1538,272),(1542,273),(1546,274),(1548,275),(1552,275),(1558,276),(1562,276),(1566,277),(1568,278),(1570,279),(1572,279),(1580,280),(1584,281),(1590,282),(1592,283),(1602,283),(1604,284),(1614,285),(1616,286),(1626,286),(1630,287),(1638,288)]
def step2120 := priorityStep (39908885100000000000000053/45014400000000000000000000) (798761683500000000000001061/900288000000000000000000000) 1035803905400000000 342057000000 731375945000000
theorem paid2120 : PrimeHeightJob row job step2120 := by
  have table : p67.wheel.CapTable box2120 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [298,300,303,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,334,335,336,337,339,340,343,344,346,347,349] = box2120 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2120 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2120 : step2120∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[597]?=some step2120 from rfl)
def box2122 : List (ℕ×ℕ) := [(1332,232),(1340,233),(1344,234),(1356,236),(1362,237),(1364,239),(1370,240),(1376,241),(1383,242),(1386,242),(1392,243),(1398,244),(1402,245),(1404,245),(1410,246),(1412,247),(1422,248),(1430,249),(1432,250),(1436,250),(1442,251),(1443,252),(1448,252),(1453,253),(1456,253),(1460,255),(1463,256),(1470,256),(1474,257),(1482,258),(1484,259),(1488,259),(1490,260),(1495,261),(1500,262),(1502,263),(1505,264),(1512,264),(1516,265),(1526,265),(1527,266),(1535,267),(1537,272)]
def step2122 := priorityStep (798761683500000000000001061/900288000000000000000000000) (44408092500000000000000059/50016000000000000000000000) 1019262744712000000 341308000000 730841426000000
theorem paid2122 : PrimeHeightJob row job step2122 := by
  have sub : box2122 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2122.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2122 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2122 : step2122∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[598]?=some step2122 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2124 : List (ℕ×ℕ) := [(1230,216),(1232,217),(1248,219),(1254,220),(1262,221),(1266,222),(1268,223),(1278,224),(1284,225),(1292,226),(1300,227),(1302,227),(1304,228),(1308,229),(1314,229),(1318,230),(1320,230),(1322,231),(1328,232),(1334,232),(1336,233),(1340,233),(1344,234),(1346,235),(1356,236),(1362,237),(1364,238),(1366,239),(1370,239),(1374,240),(1376,240),(1384,241),(1386,241),(1390,242),(1394,244),(1398,244),(1404,245),(1410,246),(1412,247),(1414,248),(1422,248),(1424,249),(1434,250),(1436,250),(1444,252)]
def step2124 := priorityStep (44408092500000000000000059/50016000000000000000000000) (799929646500000000000001063/900288000000000000000000000) 1000975902934000000 340560000000 730307687000000
theorem paid2124 : PrimeHeightJob row job step2124 := by
  have table : p67.wheel.CapTable box2124 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [250,251,254,255,257,259,260,263,265,266,267,268,269,270,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,301,302,304] = box2124 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2124 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2124 : step2124∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[599]?=some step2124 from rfl)
def box2126 : List (ℕ×ℕ) := [(1152,204),(1164,205),(1172,206),(1180,207),(1186,208),(1190,209),(1194,210),(1200,211),(1202,212),(1212,213),(1218,214),(1220,215),(1222,216),(1230,216),(1232,217),(1238,218),(1248,219),(1254,220),(1256,221),(1262,221),(1264,222),(1266,222),(1268,223),(1274,224),(1278,224),(1282,225),(1284,225),(1292,226),(1300,227),(1304,228),(1310,229),(1314,229),(1318,230),(1320,230),(1322,231),(1328,232),(1336,233),(1340,233),(1346,235),(1356,236)]
def step2126 := priorityStep (799929646500000000000001063/900288000000000000000000000) (100064203500000000000000133/112536000000000000000000000) 993809207987000000 339815000000 729774726000000
theorem paid2126 : PrimeHeightJob row job step2126 := by
  have table : p67.wheel.CapTable box2126 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [233,235,236,237,238,240,241,243,244,246,247,248,249,250,251,252,254,255,256,257,258,259,260,262,263,264,265,266,267,269,271,272,273,274,275,276,278,279,281,282] = box2126 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2126 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2126 : step2126∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[600]?=some step2126 from rfl)
def box2128 : List (ℕ×ℕ) := [(1084,192),(1092,193),(1106,195),(1110,196),(1116,197),(1122,198),(1124,199),(1130,200),(1134,201),(1136,202),(1148,203),(1152,204),(1156,205),(1164,205),(1172,206),(1180,207),(1186,208),(1188,209),(1190,209),(1194,210),(1196,211),(1200,211),(1202,212),(1204,213),(1212,213),(1218,214),(1220,215),(1222,216),(1230,216),(1232,217),(1238,218),(1246,219),(1248,219),(1254,220),(1256,221),(1262,221),(1264,222),(1268,223),(1272,224)]
def step2128 := priorityStep (100064203500000000000000133/112536000000000000000000000) (53406507300000000000000071/60019200000000000000000000) 987019400725000000 339072000000 729242544000000
theorem paid2128 : PrimeHeightJob row job step2128 := by
  have table : p67.wheel.CapTable box2128 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [219,220,223,224,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,260,261] = box2128 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2128 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2128 : step2128∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[601]?=some step2128 from rfl)
def box2130 : List (ℕ×ℕ) := [(1020,182),(1024,184),(1036,185),(1044,186),(1048,187),(1056,188),(1068,190),(1080,192),(1084,193),(1088,194),(1092,194),(1096,195),(1100,196),(1108,196),(1116,197),(1120,198),(1124,199),(1128,200),(1132,201),(1136,202),(1140,203),(1148,203),(1156,205),(1160,205),(1164,206),(1172,207),(1180,208),(1184,209),(1188,210),(1192,211),(1196,212)]
def step2130 := priorityStep (53406507300000000000000071/60019200000000000000000000) (400840795500000000000000533/450144000000000000000000000) 982700572314000000 338331000000 728711136000000
theorem paid2130 : PrimeHeightJob row job step2130 := by
  have sub : box2130 ⊆ ck67u4 := List.Sublist.subset (by decide +kernel : box2130.Sublist ck67u4)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u4 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2130 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2130 : step2130∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[602]?=some step2130 from rfl)
def box2132 : List (ℕ×ℕ) := [(966,172),(968,173),(976,174),(980,175),(990,176),(994,177),(998,178),(1008,179),(1010,180),(1014,181),(1016,181),(1020,182),(1022,183),(1026,184),(1028,185),(1034,185),(1036,185),(1042,186),(1046,186),(1048,187),(1050,187),(1056,188),(1058,188),(1062,189),(1068,189),(1070,190),(1078,191),(1084,192),(1092,193),(1098,194),(1100,195),(1106,195),(1114,197),(1116,197),(1122,198)]
def step2132 := priorityStep (400840795500000000000000533/450144000000000000000000000) (802265572500000000000001067/900288000000000000000000000) 977234375249000000 337592000000 728180503000000
theorem paid2132 : PrimeHeightJob row job step2132 := by
  have table : p67.wheel.CapTable box2132 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [179,180,183,185,189,191,192,194,195,197,198,200,201,202,203,205,206,208,209,210,211,213,214,215,216,217,218,219,220,221,222,223,225,226,227] = box2132 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2132 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2132 : step2132∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[603]?=some step2132 from rfl)
def box2134 : List (ℕ×ℕ) := [(900,162),(902,163),(908,164),(912,165),(930,166),(932,167),(936,168),(942,169),(952,170),(958,171),(960,171),(966,172),(968,173),(972,174),(976,174),(978,175),(980,175),(984,176),(990,176),(992,177),(994,177),(998,178),(1004,179),(1008,179),(1010,180),(1012,181),(1016,181),(1018,182),(1020,182),(1022,183),(1026,184),(1032,185),(1036,185),(1038,186),(1046,186),(1052,188)]
def step2134 := priorityStep (802265572500000000000001067/900288000000000000000000000) (66904129500000000000000089/75024000000000000000000000) 968785320425000000 336855000000 727650642000000
theorem paid2134 : PrimeHeightJob row job step2134 := by
  have table : p67.wheel.CapTable box2134 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [155,156,159,161,167,168,169,171,174,176,177,179,180,182,183,184,185,187,189,190,191,192,193,194,195,196,198,199,200,201,202,204,206,207,209,212] = box2134 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2134 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2134 : step2134∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[604]?=some step2134 from rfl)
def box2136 : List (ℕ×ℕ) := [(842,153),(848,154),(852,155),(860,156),(866,157),(872,158),(876,159),(886,160),(890,161),(894,162),(900,162),(902,163),(906,164),(908,164),(912,165),(920,166),(926,166),(930,166),(932,167),(938,169),(942,169),(944,170),(950,170),(956,171),(960,171),(962,172),(970,174),(976,174),(982,176),(988,176)]
def step2136 := priorityStep (66904129500000000000000089/75024000000000000000000000) (803433535500000000000001069/900288000000000000000000000) 964506165415000000 336121000000 727121552000000
theorem paid2136 : PrimeHeightJob row job step2136 := by
  have table : p67.wheel.CapTable box2136 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [135,138,139,142,144,146,148,150,151,153,155,156,158,159,161,163,165,167,168,170,171,172,173,175,177,178,181,183,186,188] = box2136 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2136 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2136 : step2136∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[605]?=some step2136 from rfl)
def box2138 : List (ℕ×ℕ) := [(800,145),(806,146),(810,147),(812,148),(816,149),(818,150),(828,151),(838,152),(842,153),(846,154),(848,154),(852,155),(858,156),(860,156),(864,157),(866,157),(870,158),(872,158),(874,159),(876,159),(880,160),(886,160),(892,162),(898,162),(900,162),(904,164),(908,164),(910,165),(912,165),(916,166),(922,166),(928,166)]
def step2138 := priorityStep (803433535500000000000001069/900288000000000000000000000) (80401751700000000000000107/90028800000000000000000000) 959730075954000000 335388000000 726593230000000
theorem paid2138 : PrimeHeightJob row job step2138 := by
  have table : p67.wheel.CapTable box2138 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [123,125,127,128,129,130,132,134,135,137,138,139,141,142,143,144,145,146,147,148,149,150,152,154,155,157,159,160,161,162,164,166] = box2138 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2138 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2138 : step2138∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[606]?=some step2138 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Index576To599
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 576 ≤ i) (hi : i < 600) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid184Direct1852To2302.paid2078
  · exact Mid184Direct1852To2302.paid2080
  · exact Mid184Direct1852To2302.paid2082
  · exact Mid184Direct1852To2302.paid2084
  · exact Mid184Direct1852To2302.paid2086
  · exact Mid184Direct1852To2302.paid2088
  · exact Mid184Direct1852To2302.paid2090
  · exact Mid184Direct1852To2302.paid2092
  · exact Mid184Direct1852To2302.paid2094
  · exact Mid184Direct1852To2302.paid2096
  · exact Mid184Direct1852To2302.paid2098
  · exact Mid184Direct1852To2302.paid2100
  · exact Mid184Direct1852To2302.paid2102
  · exact Mid184Direct1852To2302.paid2104
  · exact Mid184Direct1852To2302.paid2106
  · exact Mid184Direct1852To2302.paid2108
  · exact Mid184Direct1852To2302.paid2110
  · exact Mid184Direct1852To2302.paid2112
  · exact Mid184Direct1852To2302.paid2114
  · exact Mid184Direct1852To2302.paid2116
  · exact Mid184Direct1852To2302.paid2118
  · exact Mid184Direct1852To2302.paid2120
  · exact Mid184Direct1852To2302.paid2122
  · exact Mid184Direct1852To2302.paid2124
end ClosedCusp.Mid184Index576To599
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2140 : List (ℕ×ℕ) := [(756,138),(762,139),(768,140),(770,141),(776,142),(788,143),(790,144),(792,144),(796,145),(800,145),(806,146),(810,147),(812,148),(816,149),(818,150),(822,151),(828,151),(832,152),(838,152),(842,153),(844,154),(848,154),(852,155),(854,156),(860,156),(866,157),(872,158)]
def step2140 := priorityStep (80401751700000000000000107/90028800000000000000000000) (89400166500000000000000119/100032000000000000000000000) 956801302366000000 334658000000 726065676000000
theorem paid2140 : PrimeHeightJob row job step2140 := by
  have table : p67.wheel.CapTable box2140 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [107,109,112,113,115,118,119,120,121,123,125,127,128,129,130,131,132,133,134,135,136,138,139,140,142,144,146] = box2140 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2140 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2140 : step2140∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[607]?=some step2140 from rfl)
def box2142 : List (ℕ×ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(738,135),(742,136),(744,136),(748,137),(750,137),(752,138),(756,138),(758,139),(762,139),(766,140),(768,140),(770,141),(772,142),(776,142),(782,143),(786,143),(788,143),(792,144),(798,145),(800,145),(802,146),(808,147),(810,147),(812,148),(816,149),(818,150)]
def step2142 := priorityStep (89400166500000000000000119/100032000000000000000000000) (50324092500000000000000067/56268000000000000000000000) 944206326296000000 333930000000 725538887000000
theorem paid2142 : PrimeHeightJob row job step2142 := by
  have table : p67.wheel.CapTable box2142 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [88,90,92,94,95,97,99,101,102,103,104,105,107,108,109,111,112,113,114,115,116,117,118,120,122,123,124,126,127,128,129,130] = box2142 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2142 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2142 : step2142∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[608]?=some step2142 from rfl)
def box2144 : List (ℕ×ℕ) := [(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(698,129),(702,129),(706,130),(708,130),(712,131),(714,131),(716,132),(720,132),(726,133),(730,134),(732,134),(734,135),(738,135),(740,136),(744,136),(748,137),(750,137),(754,138),(756,138),(758,139),(764,140),(768,140)]
def step2144 := priorityStep (50324092500000000000000067/56268000000000000000000000) (805769461500000000000001073/900288000000000000000000000) 936994947790000000 333204000000 725012862000000
theorem paid2144 : PrimeHeightJob row job step2144 := by
  have table : p67.wheel.CapTable box2144 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [74,75,78,80,81,83,85,87,88,89,90,91,92,93,94,95,96,97,98,99,100,102,103,104,106,107,108,110,112] = box2144 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2144 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2144 : step2144∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[609]?=some step2144 from rfl)
def box2146 : List (ℕ×ℕ) := [(620,115),(630,116),(634,117),(642,118),(648,119),(650,120),(656,121),(660,122),(662,123),(664,124),(668,124),(672,124),(676,125),(678,125),(680,126),(682,127),(686,127),(690,128),(692,128),(694,129),(698,129),(702,129),(708,130),(712,131),(714,131),(716,132),(720,132)]
def step2146 := priorityStep (805769461500000000000001073/900288000000000000000000000) (134392240500000000000000179/150048000000000000000000000) 932623110454000000 332480000000 724487599000000
theorem paid2146 : PrimeHeightJob row job step2146 := by
  have table : p67.wheel.CapTable box2146 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [60,63,65,68,70,71,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,90,91,92,93,94] = box2146 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2146 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2146 : step2146∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[610]?=some step2146 from rfl)
def box2148 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(616,115),(620,115),(624,116),(628,116),(630,116),(632,117),(634,117),(636,118),(640,118),(642,118),(644,119),(648,119),(650,120),(652,121),(656,121),(660,122),(662,123),(664,124),(668,124),(672,124),(676,125)]
def step2148 := priorityStep (134392240500000000000000179/150048000000000000000000000) (32277496980000000000000043/36011520000000000000000000) 923512071406000000 331758000000 723963096000000
theorem paid2148 : PrimeHeightJob row job step2148 := by
  have table : p67.wheel.CapTable box2148 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [48,51,52,54,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79] = box2148 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2148 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2148 : step2148∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[611]?=some step2148 from rfl)
def box2150 : List (ℕ×ℕ) := [(552,103),(554,104),(560,105),(564,106),(566,107),(576,108),(580,109),(582,109),(586,109),(590,110),(594,110),(596,111),(598,112),(600,112),(602,113),(604,113),(608,113),(612,114),(616,115),(620,115),(624,116),(628,116),(632,117),(634,117),(636,118)]
def step2150 := priorityStep (32277496980000000000000043/36011520000000000000000000) (201880351500000000000000269/225072000000000000000000000) 921265135955000000 331038000000 723439353000000
theorem paid2150 : PrimeHeightJob row job step2150 := by
  have table : p67.wheel.CapTable box2150 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [34,35,38,40,41,44,46,47,48,49,51,52,53,54,55,56,57,58,59,60,61,62,64,65,66] = box2150 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2150 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2150 : step2150∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[612]?=some step2150 from rfl)
def box2152 : List (ℕ×ℕ) := [(518,98),(524,99),(534,100),(540,101),(544,102),(546,102),(548,103),(552,103),(554,104),(558,105),(560,105),(562,106),(564,106),(566,107),(568,108),(572,108),(576,108),(578,109),(582,109),(586,109),(590,110),(592,110),(596,111)]
def step2152 := priorityStep (201880351500000000000000269/225072000000000000000000000) (269368462500000000000000359/300096000000000000000000000) 916653494150000000 330321000000 722916367000000
theorem paid2152 : PrimeHeightJob row job step2152 := by
  have table : p67.wheel.CapTable box2152 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [20,23,27,29,30,31,32,34,35,37,38,39,40,41,42,43,44,45,47,48,49,50,52] = box2152 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2152 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2152 : step2152∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[613]?=some step2152 from rfl)
def box2154 : List (ℕ×ℕ) := [(482,92),(492,93),(504,94),(506,95),(510,96),(512,97),(514,97),(516,97),(518,98),(520,99),(524,99),(528,100),(530,100),(534,100),(536,101),(540,101),(544,102),(546,102),(550,103),(552,103),(554,104),(556,105),(560,105)]
def step2154 := priorityStep (269368462500000000000000359/300096000000000000000000000) (404344684500000000000000539/450144000000000000000000000) 904720152620000000 329605000000 722394136000000
theorem paid2154 : PrimeHeightJob row job step2154 := by
  have table : p67.wheel.CapTable box2154 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [5,9,13,14,16,17,18,19,20,21,23,25,26,27,28,29,30,31,33,34,35,36,38] = box2154 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2154 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2154 : step2154∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[614]?=some step2154 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2156 : List (ℕ×ℕ) := [(452,87),(462,88),(470,89),(476,90),(480,91),(482,92),(484,93),(486,93),(490,93),(492,93),(496,94),(498,94),(502,94),(504,94),(506,95),(508,96),(510,96),(514,97),(516,97),(518,98),(520,99),(522,99),(524,99),(526,100)]
def step2156 := priorityStep (404344684500000000000000539/450144000000000000000000000) (809273350500000000000001079/900288000000000000000000000) 899795019102000000 328891000000 721872660000000
theorem paid2156 : PrimeHeightJob row job step2156 := by
  have table : p67.wheel.CapTable box2156 := by
    rw [←(show K1Next.SmoothPrices.SparseWheel.indexedCaps IX67U2.widths IX67U2.counts [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24] = box2156 from by decide +kernel)]
    exact IX67U2.bounds _ (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) table row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2156 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2156 : step2156∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[615]?=some step2156 from rfl)
def box2158 : List (ℕ×ℕ) := [(432,82),(438,83),(440,84),(446,85),(450,86),(451,87),(452,87),(454,88),(457,88),(459,88),(462,88),(465,89),(468,89),(470,89),(473,90),(476,90),(479,91),(480,91),(482,92),(485,93),(487,93),(490,93),(492,93),(493,94)]
def step2158 := priorityStep (809273350500000000000001079/900288000000000000000000000) (749867900000000000000001/833600000000000000000000) 895659742744000000 328180000000 721351935000000
theorem paid2158 : PrimeHeightJob row job step2158 := by
  have sub : box2158 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2158.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2158 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2158 : step2158∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[616]?=some step2158 from rfl)
def box2160 : List (ℕ×ℕ) := [(410,78),(420,79),(422,80),(424,81),(426,81),(427,82),(429,82),(432,82),(434,83),(437,83),(438,83),(439,84),(440,84),(442,85),(444,85),(446,85),(447,86),(450,86),(452,87),(455,88),(458,88),(460,88),(462,88),(463,89)]
def step2160 := priorityStep (749867900000000000000001/833600000000000000000000) (810441313500000000000001081/900288000000000000000000000) 886055716438000000 327470000000 720831962000000
theorem paid2160 : PrimeHeightJob row job step2160 := by
  have sub : box2160 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2160.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2160 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2160 : step2160∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[617]?=some step2160 from rfl)
def box2162 : List (ℕ×ℕ) := [(380,73),(390,74),(392,75),(396,76),(398,77),(401,78),(403,78),(405,78),(408,78),(410,78),(413,79),(415,79),(417,79),(420,79),(422,80),(425,81),(426,81),(427,82),(430,82),(432,82),(435,83)]
def step2162 := priorityStep (810441313500000000000001081/900288000000000000000000000) (405512647500000000000000541/450144000000000000000000000) 876030542233000000 326763000000 720312737000000
theorem paid2162 : PrimeHeightJob row job step2162 := by
  have sub : box2162 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2162.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2162 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2162 : step2162∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[618]?=some step2162 from rfl)
def box2164 : List (ℕ×ℕ) := [(362,69),(366,70),(372,71),(374,72),(377,72),(378,72),(379,73),(380,73),(381,74),(383,74),(385,74),(388,74),(390,74),(392,75),(394,76),(396,76),(397,77),(398,77),(399,78),(401,78),(403,78),(406,78),(408,78)]
def step2164 := priorityStep (405512647500000000000000541/450144000000000000000000000) (270536425500000000000000361/300096000000000000000000000) 867149302986000000 326058000000 719794260000000
theorem paid2164 : PrimeHeightJob row job step2164 := by
  have sub : box2164 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2164.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2164 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2164 : step2164∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[619]?=some step2164 from rfl)
def box2166 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(350,67),(352,68),(354,68),(356,69),(358,69),(360,69),(362,69),(364,70),(366,70),(368,71),(370,71),(372,71),(375,72),(377,72),(378,72),(379,73),(380,73),(381,74),(383,74)]
def step2166 := priorityStep (270536425500000000000000361/300096000000000000000000000) (203048314500000000000000271/225072000000000000000000000) 849339912448000000 325354000000 719276529000000
theorem paid2166 : PrimeHeightJob row job step2166 := by
  have sub : box2166 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2166.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2166 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2166 : step2166∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[620]?=some step2166 from rfl)
def box2168 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(331,65),(333,65),(334,65),(336,65),(338,66),(340,66),(342,66),(344,66),(346,66),(348,67),(350,67),(352,68),(354,68),(356,69),(358,69),(360,69)]
def step2168 := priorityStep (203048314500000000000000271/225072000000000000000000000) (162555447900000000000000217/180057600000000000000000000) 846829306881000000 324653000000 718759542000000
theorem paid2168 : PrimeHeightJob row job step2168 := by
  have sub : box2168 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2168.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2168 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2168 : step2168∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[621]?=some step2168 from rfl)
def box2170 : List (ℕ×ℕ) := [(296,58),(300,59),(304,60),(310,61),(311,62),(313,62),(314,62),(316,62),(318,62),(320,63),(321,63),(323,63),(324,63),(325,64),(327,64),(329,64),(330,64),(332,65),(334,65),(336,65),(338,66)]
def step2170 := priorityStep (162555447900000000000000217/180057600000000000000000000) (135560203500000000000000181/150048000000000000000000000) 844463309005000000 323954000000 718243298000000
theorem paid2170 : PrimeHeightJob row job step2170 := by
  have sub : box2170 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2170.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2170 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2170 : step2170∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[622]?=some step2170 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2172 : List (ℕ×ℕ) := [(278,56),(288,57),(292,58),(294,58),(295,58),(296,58),(297,59),(299,59),(300,59),(302,60),(303,60),(304,60),(305,61),(307,61),(309,61),(310,61),(312,62),(314,62),(315,62),(317,62)]
def step2172 := priorityStep (135560203500000000000000181/150048000000000000000000000) (813945202500000000000001087/900288000000000000000000000) 845086487503000000 323257000000 717727795000000
theorem paid2172 : PrimeHeightJob row job step2172 := by
  have sub : box2172 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2172.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2172 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2172 : step2172∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[623]?=some step2172 from rfl)
def box2174 : List (ℕ×ℕ) := [(266,53),(270,54),(272,55),(274,56),(276,56),(277,56),(278,56),(279,57),(280,57),(282,57),(284,57),(285,57),(287,57),(288,57),(290,58),(291,58),(293,58),(294,58),(296,58),(298,59)]
def step2174 := priorityStep (813945202500000000000001087/900288000000000000000000000) (12727018500000000000000017/14067000000000000000000000) 842503042434000000 322561000000 717213031000000
theorem paid2174 : PrimeHeightJob row job step2174 := by
  have sub : box2174 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2174.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2174 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2174 : step2174∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[624]?=some step2174 from rfl)
def box2176 : List (ℕ×ℕ) := [(246,50),(252,51),(258,52),(259,52),(260,52),(261,53),(262,53),(264,53),(265,53),(266,53),(268,54),(269,54),(270,54),(271,55),(272,55),(274,56),(275,56),(277,56),(278,56),(280,57)]
def step2176 := priorityStep (12727018500000000000000017/14067000000000000000000000) (90568129500000000000000121/100032000000000000000000000) 832881903984000000 321868000000 716699005000000
theorem paid2176 : PrimeHeightJob row job step2176 := by
  have sub : box2176 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2176.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2176 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2176 : step2176∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[625]?=some step2176 from rfl)
def box2178 : List (ℕ×ℕ) := [(230,47),(240,48),(242,49),(244,50),(245,50),(246,50),(248,51),(249,51),(250,51),(252,51),(253,52),(254,52),(256,52),(257,52),(258,52),(260,52),(261,53),(262,53)]
def step2178 := priorityStep (90568129500000000000000121/100032000000000000000000000) (81569714700000000000000109/90028800000000000000000000) 825581499719000000 321177000000 716185716000000
theorem paid2178 : PrimeHeightJob row job step2178 := by
  have sub : box2178 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2178.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2178 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2178 : step2178∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[626]?=some step2178 from rfl)
def box2180 : List (ℕ×ℕ) := [(218,46),(228,47),(229,47),(230,47),(231,48),(233,48),(234,48),(235,48),(236,48),(238,48),(239,48),(240,48),(241,49),(242,49),(243,50),(244,50),(245,50),(246,50)]
def step2180 := priorityStep (81569714700000000000000109/90028800000000000000000000) (816281128500000000000001091/900288000000000000000000000) 836282752637000000 320487000000 715673161000000
theorem paid2180 : PrimeHeightJob row job step2180 := by
  have sub : box2180 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2180.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2180 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2180 : step2180∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[627]?=some step2180 from rfl)
def box2182 : List (ℕ×ℕ) := [(210,43),(212,44),(214,45),(215,45),(216,45),(217,46),(218,46),(219,47),(220,47),(221,47),(222,47),(223,47),(224,47),(225,47),(227,47),(228,47),(229,47),(230,47),(231,48)]
def step2182 := priorityStep (816281128500000000000001091/900288000000000000000000000) (68072092500000000000000091/75024000000000000000000000) 831295691581000000 319800000000 715161339000000
theorem paid2182 : PrimeHeightJob row job step2182 := by
  have sub : box2182 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2182.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2182 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2182 : step2182∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[628]?=some step2182 from rfl)
def box2184 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(201,43),(202,43),(203,43),(204,43),(205,43),(206,43),(207,43),(209,43),(210,43),(211,44),(212,44),(213,45),(214,45),(215,45),(216,45),(217,46)]
def step2184 := priorityStep (68072092500000000000000091/75024000000000000000000000) (817449091500000000000001093/900288000000000000000000000) 814667039255000000 319115000000 714650249000000
theorem paid2184 : PrimeHeightJob row job step2184 := by
  have sub : box2184 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2184.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2184 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2184 : step2184∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[629]?=some step2184 from rfl)
def box2186 : List (ℕ×ℕ) := [(182,38),(186,39),(188,40),(189,41),(190,41),(191,41),(192,41),(193,41),(194,41),(195,41),(196,41),(197,42),(198,42),(199,42),(200,42),(201,43),(202,43),(203,43),(204,43)]
def step2186 := priorityStep (817449091500000000000001093/900288000000000000000000000) (409016536500000000000000547/450144000000000000000000000) 811157801085000000 318431000000 714139888000000
theorem paid2186 : PrimeHeightJob row job step2186 := by
  have sub : box2186 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2186.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2186 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2186 : step2186∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[630]?=some step2186 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Index600To623
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 600 ≤ i) (hi : i < 624) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid184Direct1852To2302.paid2126
  · exact Mid184Direct1852To2302.paid2128
  · exact Mid184Direct1852To2302.paid2130
  · exact Mid184Direct1852To2302.paid2132
  · exact Mid184Direct1852To2302.paid2134
  · exact Mid184Direct1852To2302.paid2136
  · exact Mid184Direct1852To2302.paid2138
  · exact Mid184Direct1852To2302.paid2140
  · exact Mid184Direct1852To2302.paid2142
  · exact Mid184Direct1852To2302.paid2144
  · exact Mid184Direct1852To2302.paid2146
  · exact Mid184Direct1852To2302.paid2148
  · exact Mid184Direct1852To2302.paid2150
  · exact Mid184Direct1852To2302.paid2152
  · exact Mid184Direct1852To2302.paid2154
  · exact Mid184Direct1852To2302.paid2156
  · exact Mid184Direct1852To2302.paid2158
  · exact Mid184Direct1852To2302.paid2160
  · exact Mid184Direct1852To2302.paid2162
  · exact Mid184Direct1852To2302.paid2164
  · exact Mid184Direct1852To2302.paid2166
  · exact Mid184Direct1852To2302.paid2168
  · exact Mid184Direct1852To2302.paid2170
  · exact Mid184Direct1852To2302.paid2172
end ClosedCusp.Mid184Index600To623
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2188 : List (ℕ×ℕ) := [(168,36),(176,37),(178,38),(179,38),(180,38),(181,38),(182,38),(183,39),(184,39),(185,39),(186,39),(187,40),(188,40),(189,41),(190,41),(191,41)]
def step2188 := priorityStep (409016536500000000000000547/450144000000000000000000000) (54574470300000000000000073/60019200000000000000000000) 799536605634000000 317750000000 713630257000000
theorem paid2188 : PrimeHeightJob row job step2188 := by
  have sub : box2188 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2188.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2188 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2188 : step2188∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[631]?=some step2188 from rfl)
def box2190 : List (ℕ×ℕ) := [(158,34),(162,35),(167,36),(168,36),(169,37),(170,37),(171,37),(172,37),(173,37),(174,37),(175,37),(176,37),(177,38),(178,38),(179,38),(180,38)]
def step2190 := priorityStep (54574470300000000000000073/60019200000000000000000000) (102400129500000000000000137/112536000000000000000000000) 795037765236000000 317070000000 713121352000000
theorem paid2190 : PrimeHeightJob row job step2190 := by
  have sub : box2190 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2190.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2190 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2190 : step2190∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[632]?=some step2190 from rfl)
def box2192 : List (ℕ×ℕ) := [(156,33),(157,34),(158,34),(159,35),(160,35),(161,35),(162,35),(163,36),(164,36),(165,36),(166,36),(167,36),(168,36),(169,37)]
def step2192 := priorityStep (102400129500000000000000137/112536000000000000000000000) (819785017500000000000001097/900288000000000000000000000) 786610742651000000 316393000000 712613172000000
theorem paid2192 : PrimeHeightJob row job step2192 := by
  have sub : box2192 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2192.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2192 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2192 : step2192∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[633]?=some step2192 from rfl)
def box2194 : List (ℕ×ℕ) := [(140,30),(146,31),(148,32),(149,32),(150,32),(151,32),(152,32),(153,33),(154,33),(155,33),(156,33),(157,34),(158,34)]
def step2194 := priorityStep (819785017500000000000001097/900288000000000000000000000) (45576055500000000000000061/50016000000000000000000000) 760690475601000000 315717000000 712105716000000
theorem paid2194 : PrimeHeightJob row job step2194 := by
  have sub : box2194 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2194.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2194 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2194 : step2194∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[634]?=some step2194 from rfl)
def box2196 : List (ℕ×ℕ) := [(136,29),(139,30),(140,30),(141,31),(142,31),(143,31),(144,31),(145,31),(146,31),(147,32),(148,32),(149,32)]
def step2196 := priorityStep (45576055500000000000000061/50016000000000000000000000) (820952980500000000000001099/900288000000000000000000000) 755808549923000000 315043000000 711598982000000
theorem paid2196 : PrimeHeightJob row job step2196 := by
  have sub : box2196 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2196.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2196 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2196 : step2196∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[635]?=some step2196 from rfl)
def box2198 : List (ℕ×ℕ) := [(126,27),(130,28),(131,29),(132,29),(133,29),(134,29),(135,29),(136,29),(137,30),(138,30),(139,30),(140,30)]
def step2198 := priorityStep (820952980500000000000001099/900288000000000000000000000) (8215369620000000000000011/9002880000000000000000000) 746783327178000000 314371000000 711092969000000
theorem paid2198 : PrimeHeightJob row job step2198 := by
  have sub : box2198 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2198.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2198 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2198 : step2198∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[636]?=some step2198 from rfl)
def box2200 : List (ℕ×ℕ) := [(120,26),(122,27),(123,27),(124,27),(125,27),(126,27),(127,28),(128,28),(129,28),(130,28),(131,29)]
def step2200 := priorityStep (8215369620000000000000011/9002880000000000000000000) (274040314500000000000000367/300096000000000000000000000) 737797570018000000 313701000000 710587675000000
theorem paid2200 : PrimeHeightJob row job step2200 := by
  have sub : box2200 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2200.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2200 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2200 : step2200∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[637]?=some step2200 from rfl)
def box2202 : List (ℕ×ℕ) := [(110,24),(114,25),(115,26),(116,26),(117,26),(118,26),(119,26),(120,26),(121,27),(122,27),(123,27)]
def step2202 := priorityStep (274040314500000000000000367/300096000000000000000000000) (411352462500000000000000551/450144000000000000000000000) 733755359920000000 313033000000 710083099000000
theorem paid2202 : PrimeHeightJob row job step2202 := by
  have sub : box2202 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2202.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2202 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2202 : step2202∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[638]?=some step2202 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2204 : List (ℕ×ℕ) := [(108,24),(109,24),(110,24),(111,25),(112,25),(113,25),(114,25),(115,26),(116,26)]
def step2204 := priorityStep (411352462500000000000000551/450144000000000000000000000) (823288906500000000000001103/900288000000000000000000000) 741572175826000000 312367000000 709579239000000
theorem paid2204 : PrimeHeightJob row job step2204 := by
  have sub : box2204 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2204.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2204 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2204 : step2204∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[639]?=some step2204 from rfl)
def box2206 : List (ℕ×ℕ) := [(100,23),(102,24),(103,24),(104,24),(105,24),(106,24),(107,24),(108,24),(109,24)]
def step2206 := priorityStep (823288906500000000000001103/900288000000000000000000000) (17164018500000000000000023/18756000000000000000000000) 741142851493000000 311703000000 709076093000000
theorem paid2206 : PrimeHeightJob row job step2206 := by
  have sub : box2206 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2206.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2206 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2206 : step2206∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[640]?=some step2206 from rfl)
def box2208 : List (ℕ×ℕ) := [(94,22),(96,23),(97,23),(98,23),(99,23),(100,23),(101,24),(102,24)]
def step2208 := priorityStep (17164018500000000000000023/18756000000000000000000000) (164891373900000000000000221/180057600000000000000000000) 740351562766000000 311041000000 708573660000000
theorem paid2208 : PrimeHeightJob row job step2208 := by
  have sub : box2208 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2208.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2208 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2208 : step2208∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[641]?=some step2208 from rfl)
def box2210 : List (ℕ×ℕ) := [(84,20),(90,21),(91,22),(92,22),(93,22),(94,22),(95,23),(96,23)]
def step2210 := priorityStep (164891373900000000000000221/180057600000000000000000000) (412520425500000000000000553/450144000000000000000000000) 732289310023000000 310380000000 708071939000000
theorem paid2210 : PrimeHeightJob row job step2210 := by
  have sub : box2210 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2210.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2210 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2210 : step2210∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[642]?=some step2210 from rfl)
def box2212 : List (ℕ×ℕ) := [(80,19),(84,20),(85,21),(86,21),(87,21),(88,21),(89,21),(90,21)]
def step2212 := priorityStep (412520425500000000000000553/450144000000000000000000000) (30578697500000000000000041/33344000000000000000000000) 726912681825000000 309722000000 707570928000000
theorem paid2212 : PrimeHeightJob row job step2212 := by
  have sub : box2212 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2212.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2212 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2212 : step2212∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[643]?=some step2212 from rfl)
def box2214 : List (ℕ×ℕ) := [(76,18),(79,19),(80,19),(81,20),(82,20),(83,20),(84,20)]
def step2214 := priorityStep (30578697500000000000000041/33344000000000000000000000) (206552203500000000000000277/225072000000000000000000000) 711110253959000000 309065000000 707070625000000
theorem paid2214 : PrimeHeightJob row job step2214 := by
  have sub : box2214 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2214.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2214 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2214 : step2214∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[644]?=some step2214 from rfl)
def box2216 : List (ℕ×ℕ) := [(70,17),(75,18),(76,18),(77,19),(78,19),(79,19)]
def step2216 := priorityStep (206552203500000000000000277/225072000000000000000000000) (826792795500000000000001109/900288000000000000000000000) 705851630905000000 308410000000 706571030000000
theorem paid2216 : PrimeHeightJob row job step2216 := by
  have sub : box2216 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2216.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2216 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2216 : step2216∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[645]?=some step2216 from rfl)
def box2218 : List (ℕ×ℕ) := [(70,17),(71,18),(72,18),(73,18),(74,18),(75,18)]
def step2218 := priorityStep (826792795500000000000001109/900288000000000000000000000) (27579225900000000000000037/30009600000000000000000000) 698919809606000000 307757000000 706072140000000
theorem paid2218 : PrimeHeightJob row job step2218 := by
  have sub : box2218 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2218.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2218 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2218 : step2218∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[646]?=some step2218 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2220 : List (ℕ×ℕ) := [(66,16),(67,17),(68,17),(69,17),(70,17)]
def step2220 := priorityStep (27579225900000000000000037/30009600000000000000000000) (827960758500000000000001111/900288000000000000000000000) 683815151282000000 307106000000 705573954000000
theorem paid2220 : PrimeHeightJob row job step2220 := by
  have sub : box2220 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2220.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2220 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2220 : step2220∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[647]?=some step2220 from rfl)
def box2222 : List (ℕ×ℕ) := [(60,15),(62,16),(63,16),(64,16),(65,16),(66,16)]
def step2222 := priorityStep (827960758500000000000001111/900288000000000000000000000) (103568092500000000000000139/112536000000000000000000000) 687679252419000000 306456000000 705076470000000
theorem paid2222 : PrimeHeightJob row job step2222 := by
  have sub : box2222 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2222.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2222 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2222 : step2222∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[648]?=some step2222 from rfl)
def box2224 : List (ℕ×ℕ) := [(56,14),(58,15),(59,15),(60,15),(61,16),(62,16)]
def step2224 := priorityStep (103568092500000000000000139/112536000000000000000000000) (276376240500000000000000371/300096000000000000000000000) 674237922273000000 305809000000 704579687000000
theorem paid2224 : PrimeHeightJob row job step2224 := by
  have sub : box2224 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2224.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2224 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2224 : step2224∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[649]?=some step2224 from rfl)
def box2226 : List (ℕ×ℕ) := [(55,14),(56,14),(57,15),(58,15)]
def step2226 := priorityStep (276376240500000000000000371/300096000000000000000000000) (414856351500000000000000557/450144000000000000000000000) 668696402645000000 305163000000 704083604000000
theorem paid2226 : PrimeHeightJob row job step2226 := by
  have sub : box2226 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2226.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2226 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2226 : step2226∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[650]?=some step2226 from rfl)
def box2228 : List (ℕ×ℕ) := [(50,13),(52,14),(53,14),(54,14)]
def step2228 := priorityStep (414856351500000000000000557/450144000000000000000000000) (166059336900000000000000223/180057600000000000000000000) 670529281180000000 304519000000 703588219000000
theorem paid2228 : PrimeHeightJob row job step2228 := by
  have sub : box2228 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2228.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2228 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2228 : step2228∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[651]?=some step2228 from rfl)
def box2230 : List (ℕ×ℕ) := [(48,12),(49,13),(50,13),(51,14)]
def step2230 := priorityStep (166059336900000000000000223/180057600000000000000000000) (23080018500000000000000031/25008000000000000000000000) 654853610757000000 303877000000 703093531000000
theorem paid2230 : PrimeHeightJob row job step2230 := by
  have sub : box2230 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2230.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2230 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2230 : step2230∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[652]?=some step2230 from rfl)
def box2232 : List (ℕ×ℕ) := [(46,12),(47,12),(48,12)]
def step2232 := priorityStep (23080018500000000000000031/25008000000000000000000000) (831464647500000000000001117/900288000000000000000000000) 637584285426000000 303237000000 702599538000000
theorem paid2232 : PrimeHeightJob row job step2232 := by
  have sub : box2232 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2232.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2232 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2232 : step2232∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[653]?=some step2232 from rfl)
def box2234 : List (ℕ×ℕ) := [(42,11),(43,12),(44,12),(45,12)]
def step2234 := priorityStep (831464647500000000000001117/900288000000000000000000000) (416024314500000000000000559/450144000000000000000000000) 632098114631000000 302598000000 702106238000000
theorem paid2234 : PrimeHeightJob row job step2234 := by
  have sub : box2234 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2234.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2234 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2234 : step2234∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[654]?=some step2234 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Index624To647
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 624 ≤ i) (hi : i < 648) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid184Direct1852To2302.paid2174
  · exact Mid184Direct1852To2302.paid2176
  · exact Mid184Direct1852To2302.paid2178
  · exact Mid184Direct1852To2302.paid2180
  · exact Mid184Direct1852To2302.paid2182
  · exact Mid184Direct1852To2302.paid2184
  · exact Mid184Direct1852To2302.paid2186
  · exact Mid184Direct1852To2302.paid2188
  · exact Mid184Direct1852To2302.paid2190
  · exact Mid184Direct1852To2302.paid2192
  · exact Mid184Direct1852To2302.paid2194
  · exact Mid184Direct1852To2302.paid2196
  · exact Mid184Direct1852To2302.paid2198
  · exact Mid184Direct1852To2302.paid2200
  · exact Mid184Direct1852To2302.paid2202
  · exact Mid184Direct1852To2302.paid2204
  · exact Mid184Direct1852To2302.paid2206
  · exact Mid184Direct1852To2302.paid2208
  · exact Mid184Direct1852To2302.paid2210
  · exact Mid184Direct1852To2302.paid2212
  · exact Mid184Direct1852To2302.paid2214
  · exact Mid184Direct1852To2302.paid2216
  · exact Mid184Direct1852To2302.paid2218
  · exact Mid184Direct1852To2302.paid2220
end ClosedCusp.Mid184Index624To647
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2236 : List (ℕ×ℕ) := [(40,11),(41,11),(42,11)]
def step2236 := priorityStep (416024314500000000000000559/450144000000000000000000000) (277544203500000000000000373/300096000000000000000000000) 625082194208000000 301962000000 701613631000000
theorem paid2236 : PrimeHeightJob row job step2236 := by
  have sub : box2236 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2236.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2236 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2236 : step2236∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[655]?=some step2236 from rfl)
def box2238 : List (ℕ×ℕ) := [(36,10),(38,11),(39,11),(40,11)]
def step2238 := priorityStep (277544203500000000000000373/300096000000000000000000000) (5207603700000000000000007/5626800000000000000000000) 632892109168000000 301327000000 701121714000000
theorem paid2238 : PrimeHeightJob row job step2238 := by
  have sub : box2238 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2238.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2238 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2238 : step2238∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[656]?=some step2238 from rfl)
def box2240 : List (ℕ×ℕ) := [(36,10),(37,11)]
def step2240 := priorityStep (5207603700000000000000007/5626800000000000000000000) (833800573500000000000001121/900288000000000000000000000) 618051512083000000 300693000000 700630487000000
theorem paid2240 : PrimeHeightJob row job step2240 := by
  have sub : box2240 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2240.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2240 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2240 : step2240∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[657]?=some step2240 from rfl)
def box2242 : List (ℕ×ℕ) := [(32,9),(34,10),(35,10)]
def step2242 := priorityStep (833800573500000000000001121/900288000000000000000000000) (139064092500000000000000187/150048000000000000000000000) 609437645689000000 300062000000 700139948000000
theorem paid2242 : PrimeHeightJob row job step2242 := by
  have sub : box2242 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2242.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2242 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2242 : step2242∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[658]?=some step2242 from rfl)
def box2244 : List (ℕ×ℕ) := [(32,9),(33,10)]
def step2244 := priorityStep (139064092500000000000000187/150048000000000000000000000) (834968536500000000000001123/900288000000000000000000000) 592592044966000000 299433000000 699650095000000
theorem paid2244 : PrimeHeightJob row job step2244 := by
  have sub : box2244 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2244.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2244 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2244 : step2244∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[659]?=some step2244 from rfl)
def box2246 : List (ℕ×ℕ) := [(30,8),(31,9)]
def step2246 := priorityStep (834968536500000000000001123/900288000000000000000000000) (208888129500000000000000281/225072000000000000000000000) 549925489729000000 298805000000 699160927000000
theorem paid2246 : PrimeHeightJob row job step2246 := by
  have sub : box2246 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2246.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2246 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2246 : step2246∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[660]?=some step2246 from rfl)
def box2248 : List (ℕ×ℕ) := [(26,7),(28,8),(29,8)]
def step2248 := priorityStep (208888129500000000000000281/225072000000000000000000000) (743232444000000000000001/800256000000000000000000) 538570623009000000 298179000000 698672442000000
theorem paid2248 : PrimeHeightJob row job step2248 := by
  have sub : box2248 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2248.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2248 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2248 : step2248∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[661]?=some step2248 from rfl)
def box2250 : List (ℕ×ℕ) := [(26,7),(27,8)]
def step2250 := priorityStep (743232444000000000000001/800256000000000000000000) (418360240500000000000000563/450144000000000000000000000) 525127833693000000 297554000000 698184640000000
theorem paid2250 : PrimeHeightJob row job step2250 := by
  have sub : box2250 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2250.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2250 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2250 : step2250∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[662]?=some step2250 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2252 : List (ℕ×ℕ) := [(25,7),(26,7)]
def step2252 := priorityStep (418360240500000000000000563/450144000000000000000000000) (837304462500000000000001127/900288000000000000000000000) 500246092798000000 296932000000 697697518000000
theorem paid2252 : PrimeHeightJob row job step2252 := by
  have sub : box2252 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2252.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2252 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2252 : step2252∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[663]?=some step2252 from rfl)
def box2254 : List (ℕ×ℕ) := [(23,7),(24,7)]
def step2254 := priorityStep (837304462500000000000001127/900288000000000000000000000) (34912018500000000000000047/37512000000000000000000000) 511865870828000000 296311000000 697211076000000
theorem paid2254 : PrimeHeightJob row job step2254 := by
  have sub : box2254 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2254.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2254 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2254 : step2254∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[664]?=some step2254 from rfl)
def box2256 : List (ℕ×ℕ) := [(22,7),(23,7)]
def step2256 := priorityStep (34912018500000000000000047/37512000000000000000000000) (838472425500000000000001129/900288000000000000000000000) 522917547748000000 295692000000 696725311000000
theorem paid2256 : PrimeHeightJob row job step2256 := by
  have sub : box2256 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2256.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2256 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2256 : step2256∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[665]?=some step2256 from rfl)
def box2258 : List (ℕ×ℕ) := [(20,6),(21,7)]
def step2258 := priorityStep (838472425500000000000001129/900288000000000000000000000) (83905640700000000000000113/90028800000000000000000000) 508839177278000000 295074000000 696240223000000
theorem paid2258 : PrimeHeightJob row job step2258 := by
  have sub : box2258 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2258.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2258 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2258 : step2258∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[666]?=some step2258 from rfl)
def box2260 : List (ℕ×ℕ) := [(19,6),(20,6)]
def step2260 := priorityStep (83905640700000000000000113/90028800000000000000000000) (279880129500000000000000377/300096000000000000000000000) 465274898187000000 294459000000 695755810000000
theorem paid2260 : PrimeHeightJob row job step2260 := by
  have sub : box2260 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2260.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2260 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2260 : step2260∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[667]?=some step2260 from rfl)
def box2262 : List (ℕ×ℕ) := [(18,6),(19,6)]
def step2262 := priorityStep (279880129500000000000000377/300096000000000000000000000) (210056092500000000000000283/225072000000000000000000000) 472619949479000000 293845000000 695272070000000
theorem paid2262 : PrimeHeightJob row job step2262 := by
  have sub : box2262 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2262.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2262 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2262 : step2262∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[668]?=some step2262 from rfl)
def box2264 : List (ℕ×ℕ) := [(16,5),(17,6),(18,6)]
def step2264 := priorityStep (210056092500000000000000283/225072000000000000000000000) (840808351500000000000001133/900288000000000000000000000) 471697133921000000 293232000000 694789003000000
theorem paid2264 : PrimeHeightJob row job step2264 := by
  have sub : box2264 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2264.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2264 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2264 : step2264∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[669]?=some step2264 from rfl)
def box2266 : List (ℕ×ℕ) := [(16,5),(17,6)]
def step2266 := priorityStep (840808351500000000000001133/900288000000000000000000000) (15581339500000000000000021/16672000000000000000000000) 450370194175000000 292622000000 694306606000000
theorem paid2266 : PrimeHeightJob row job step2266 := by
  have sub : box2266 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2266.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2266 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2266 : step2266∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[670]?=some step2266 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2268 : List (ℕ×ℕ) := [(15,5),(16,5)]
def step2268 := priorityStep (15581339500000000000000021/16672000000000000000000000) (168395262900000000000000227/180057600000000000000000000) 406819389898000000 292013000000 693824879000000
theorem paid2268 : PrimeHeightJob row job step2268 := by
  have sub : box2268 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2268.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2268 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2268 : step2268∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[671]?=some step2268 from rfl)
def box2270 : List (ℕ×ℕ) := [(14,5),(15,5)]
def step2270 := priorityStep (168395262900000000000000227/180057600000000000000000000) (52660018500000000000000071/56268000000000000000000000) 408868715945000000 291406000000 693343820000000
theorem paid2270 : PrimeHeightJob row job step2270 := by
  have sub : box2270 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2270.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2270 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2270 : step2270∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[672]?=some step2270 from rfl)
def box2272 : List (ℕ×ℕ) := [(13,5),(14,5)]
def step2272 := priorityStep (52660018500000000000000071/56268000000000000000000000) (281048092500000000000000379/300096000000000000000000000) 409506471365000000 290800000000 692863427000000
theorem paid2272 : PrimeHeightJob row job step2272 := by
  have sub : box2272 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2272.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2272 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2272 : step2272∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[673]?=some step2272 from rfl)
def box2274 : List (ℕ×ℕ) := [(12,4),(13,5)]
def step2274 := priorityStep (281048092500000000000000379/300096000000000000000000000) (421864129500000000000000569/450144000000000000000000000) 395061696644000000 290196000000 692383700000000
theorem paid2274 : PrimeHeightJob row job step2274 := by
  have sub : box2274 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2274.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2274 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2274 : step2274∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[674]?=some step2274 from rfl)
def box2276 : List (ℕ×ℕ) := [(12,4)]
def step2276 := priorityStep (421864129500000000000000569/450144000000000000000000000) (844312240500000000000001139/900288000000000000000000000) 324616612281000000 289594000000 691904636000000
theorem paid2276 : PrimeHeightJob row job step2276 := by
  have sub : box2276 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2276.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2276 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2276 : step2276∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[675]?=some step2276 from rfl)
def box2278 : List (ℕ×ℕ) := [(11,4),(12,4)]
def step2278 := priorityStep (844312240500000000000001139/900288000000000000000000000) (14081603700000000000000019/15004800000000000000000000) 320768638700000000 288994000000 691426235000000
theorem paid2278 : PrimeHeightJob row job step2278 := by
  have sub : box2278 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2278.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2278 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2278 : step2278∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[676]?=some step2278 from rfl)
def box2280 : List (ℕ×ℕ) := [(11,4)]
def step2280 := priorityStep (14081603700000000000000019/15004800000000000000000000) (845480203500000000000001141/900288000000000000000000000) 315090744567000000 288395000000 690948495000000
theorem paid2280 : PrimeHeightJob row job step2280 := by
  have sub : box2280 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2280.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2280 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2280 : step2280∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[677]?=some step2280 from rfl)
def box2282 : List (ℕ×ℕ) := [(10,4)]
def step2282 := priorityStep (845480203500000000000001141/900288000000000000000000000) (423032092500000000000000571/450144000000000000000000000) 307363963243000000 287798000000 690471415000000
theorem paid2282 : PrimeHeightJob row job step2282 := by
  have sub : box2282 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2282.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2282 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2282 : step2282∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[678]?=some step2282 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Index648To671
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 648 ≤ i) (hi : i < 672) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid184Direct1852To2302.paid2222
  · exact Mid184Direct1852To2302.paid2224
  · exact Mid184Direct1852To2302.paid2226
  · exact Mid184Direct1852To2302.paid2228
  · exact Mid184Direct1852To2302.paid2230
  · exact Mid184Direct1852To2302.paid2232
  · exact Mid184Direct1852To2302.paid2234
  · exact Mid184Direct1852To2302.paid2236
  · exact Mid184Direct1852To2302.paid2238
  · exact Mid184Direct1852To2302.paid2240
  · exact Mid184Direct1852To2302.paid2242
  · exact Mid184Direct1852To2302.paid2244
  · exact Mid184Direct1852To2302.paid2246
  · exact Mid184Direct1852To2302.paid2248
  · exact Mid184Direct1852To2302.paid2250
  · exact Mid184Direct1852To2302.paid2252
  · exact Mid184Direct1852To2302.paid2254
  · exact Mid184Direct1852To2302.paid2256
  · exact Mid184Direct1852To2302.paid2258
  · exact Mid184Direct1852To2302.paid2260
  · exact Mid184Direct1852To2302.paid2262
  · exact Mid184Direct1852To2302.paid2264
  · exact Mid184Direct1852To2302.paid2266
  · exact Mid184Direct1852To2302.paid2268
end ClosedCusp.Mid184Index648To671
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2284 : List (ℕ×ℕ) := [(9,4),(10,4)]
def step2284 := priorityStep (423032092500000000000000571/450144000000000000000000000) (94072018500000000000000127/100032000000000000000000000) 297348763712000000 287202000000 689994993000000
theorem paid2284 : PrimeHeightJob row job step2284 := by
  have sub : box2284 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2284.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2284 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2284 : step2284∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[679]?=some step2284 from rfl)
def box2286 : List (ℕ×ℕ) := [(8,3),(9,4)]
def step2286 := priorityStep (94072018500000000000000127/100032000000000000000000000) (105904018500000000000000143/112536000000000000000000000) 282724775824000000 286608000000 689519228000000
theorem paid2286 : PrimeHeightJob row job step2286 := by
  have sub : box2286 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2286.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2286 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2286 : step2286∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[680]?=some step2286 from rfl)
def box2288 : List (ℕ×ℕ) := [(8,3),(9,4)]
def step2288 := priorityStep (105904018500000000000000143/112536000000000000000000000) (169563225900000000000000229/180057600000000000000000000) 252839845853000000 286016000000 689044119000000
theorem paid2288 : PrimeHeightJob row job step2288 := by
  have sub : box2288 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2288.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2288 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2288 : step2288∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[681]?=some step2288 from rfl)
def box2290 : List (ℕ×ℕ) := [(8,3)]
def step2290 := priorityStep (169563225900000000000000229/180057600000000000000000000) (141400018500000000000000191/150048000000000000000000000) 188123811995000000 285426000000 688569664000000
theorem paid2290 : PrimeHeightJob row job step2290 := by
  have sub : box2290 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2290.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2290 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2290 : step2290∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[682]?=some step2290 from rfl)
def box2292 : List (ℕ×ℕ) := [(7,3),(8,3)]
def step2292 := priorityStep (141400018500000000000000191/150048000000000000000000000) (848984092500000000000001147/900288000000000000000000000) 171594368344000000 284837000000 688095862000000
theorem paid2292 : PrimeHeightJob row job step2292 := by
  have sub : box2292 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2292.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2292 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2292 : step2292∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[683]?=some step2292 from rfl)
def box2294 : List (ℕ×ℕ) := [(7,3)]
def step2294 := priorityStep (848984092500000000000001147/900288000000000000000000000) (212392018500000000000000287/225072000000000000000000000) 152169612497000000 284249000000 687622712000000
theorem paid2294 : PrimeHeightJob row job step2294 := by
  have sub : box2294 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2294.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2294 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2294 : step2294∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[684]?=some step2294 from rfl)
def box2296 : List (ℕ×ℕ) := [(6,2),(7,3)]
def step2296 := priorityStep (212392018500000000000000287/225072000000000000000000000) (283384018500000000000000383/300096000000000000000000000) 126420422927000000 283663000000 687150212000000
theorem paid2296 : PrimeHeightJob row job step2296 := by
  have sub : box2296 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2296.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2296 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2296 : step2296∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[685]?=some step2296 from rfl)
def box2298 : List (ℕ×ℕ) := [(6,2)]
def step2298 := priorityStep (283384018500000000000000383/300096000000000000000000000) (17014720740000000000000023/18005760000000000000000000) 68929166525000000 283079000000 686678361000000
theorem paid2298 : PrimeHeightJob row job step2298 := by
  have sub : box2298 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2298.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2298 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2298 : step2298∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[686]?=some step2298 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
def box2300 : List (ℕ×ℕ) := [(6,2)]
def step2300 := priorityStep (17014720740000000000000023/18005760000000000000000000) (851320018500000000000001151/900288000000000000000000000) 48901274240000000 282497000000 686207157000000
theorem paid2300 : PrimeHeightJob row job step2300 := by
  have sub : box2300 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2300.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2300 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2300 : step2300∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[687]?=some step2300 from rfl)
def box2302 : List (ℕ×ℕ) := [(6,2)]
def step2302 := priorityStep (851320018500000000000001151/900288000000000000000000000) (739500000000000000000001/781500000000000000000000) 26019791823000000 281916000000 685736600000000
theorem paid2302 : PrimeHeightJob row job step2302 := by
  have sub : box2302 ⊆ ck67u1 := List.Sublist.subset (by decide +kernel : box2302.Sublist ck67u1)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc => sk67u1 c (sub hc)) row Mid184Direct1852To2302.admiss Mid184Direct1852To2302.degree 187 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2302 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan2302 : step2302∈LocalRow15Curve1Over1At184To187.steps := List.mem_of_getElem? (show LocalRow15Curve1Over1At184To187.steps[688]?=some step2302 from rfl)
end ClosedCusp.Mid184Direct1852To2302
namespace ClosedCusp.Mid184Index672To688
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 672 ≤ i) (hi : i < 689) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid184Direct1852To2302.paid2270
  · exact Mid184Direct1852To2302.paid2272
  · exact Mid184Direct1852To2302.paid2274
  · exact Mid184Direct1852To2302.paid2276
  · exact Mid184Direct1852To2302.paid2278
  · exact Mid184Direct1852To2302.paid2280
  · exact Mid184Direct1852To2302.paid2282
  · exact Mid184Direct1852To2302.paid2284
  · exact Mid184Direct1852To2302.paid2286
  · exact Mid184Direct1852To2302.paid2288
  · exact Mid184Direct1852To2302.paid2290
  · exact Mid184Direct1852To2302.paid2292
  · exact Mid184Direct1852To2302.paid2294
  · exact Mid184Direct1852To2302.paid2296
  · exact Mid184Direct1852To2302.paid2298
  · exact Mid184Direct1852To2302.paid2300
  · exact Mid184Direct1852To2302.paid2302
end ClosedCusp.Mid184Index672To688
namespace ClosedCusp.Mid184FullyPaid
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have size : steps.length=689 := by decide +kernel
  have gate : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
    by_cases h0 : i < 3
    · exact Mid184Index0To2.paid pe i (by omega) h0
    by_cases h1 : i < 24
    · exact Mid184Index3To23.paid pe i (by omega) h1
    by_cases h2 : i < 48
    · exact Mid184Index24To47.paid pe i (by omega) h2
    by_cases h3 : i < 72
    · exact Mid184Index48To71.paid pe i (by omega) h3
    by_cases h4 : i < 96
    · exact Mid184Index72To95.paid pe i (by omega) h4
    by_cases h5 : i < 120
    · exact Mid184Index96To119.paid pe i (by omega) h5
    by_cases h6 : i < 144
    · exact Mid184Index120To143.paid pe i (by omega) h6
    by_cases h7 : i < 168
    · exact Mid184Index144To167.paid pe i (by omega) h7
    by_cases h8 : i < 192
    · exact Mid184Index168To191.paid pe i (by omega) h8
    by_cases h9 : i < 216
    · exact Mid184Index192To215.paid pe i (by omega) h9
    by_cases h10 : i < 240
    · exact Mid184Index216To239.paid pe i (by omega) h10
    by_cases h11 : i < 264
    · exact Mid184Index240To263.paid pe i (by omega) h11
    by_cases h12 : i < 288
    · exact Mid184Index264To287.paid pe i (by omega) h12
    by_cases h13 : i < 312
    · exact Mid184Index288To311.paid pe i (by omega) h13
    by_cases h14 : i < 336
    · exact Mid184Index312To335.paid pe i (by omega) h14
    by_cases h15 : i < 360
    · exact Mid184Index336To359.paid pe i (by omega) h15
    by_cases h16 : i < 384
    · exact Mid184Index360To383.paid pe i (by omega) h16
    by_cases h17 : i < 408
    · exact Mid184Index384To407.paid pe i (by omega) h17
    by_cases h18 : i < 432
    · exact Mid184Index408To431.paid pe i (by omega) h18
    by_cases h19 : i < 456
    · exact Mid184Index432To455.paid pe i (by omega) h19
    by_cases h20 : i < 480
    · exact Mid184Index456To479.paid pe i (by omega) h20
    by_cases h21 : i < 504
    · exact Mid184Index480To503.paid pe i (by omega) h21
    by_cases h22 : i < 528
    · exact Mid184Index504To527.paid pe i (by omega) h22
    by_cases h23 : i < 552
    · exact Mid184Index528To551.paid pe i (by omega) h23
    by_cases h24 : i < 576
    · exact Mid184Index552To575.paid pe i (by omega) h24
    by_cases h25 : i < 600
    · exact Mid184Index576To599.paid pe i (by omega) h25
    by_cases h26 : i < 624
    · exact Mid184Index600To623.paid pe i (by omega) h26
    by_cases h27 : i < 648
    · exact Mid184Index624To647.paid pe i (by omega) h27
    by_cases h28 : i < 672
    · exact Mid184Index648To671.paid pe i (by omega) h28
    exact Mid184Index672To688.paid pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using gate
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row NativeFunding15.gain :=
  LocalRow15Curve1Over1At184To187.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding15.credit pe) (by decide +kernel) NativeFunding15.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (187:ℚ) at ht
  have e : 187=t := by simpa using ht
  rw [← e] <;> decide +kernel
end ClosedCusp.Mid184FullyPaid
