import RowWheel
import S8.RealRows.ActualS8Row265
import Caps67u4
import Caps73u1
import CapsGroup109
import CapsGroup113
import CapsGroup127
import S8.RealRows.Remainder
import Caps67u1
import CapsGroup97
namespace ClosedCusp.HighWheel.CommonWheel265At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row265
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ117K2 : List (ℕ×ℕ) := [(21804,3131),(21924,3148),(22064,3168),(22208,3184),(22392,3207),(22404,3210),(22516,3228),(22556,3237),(22604,3243),(22716,3255),(22860,3274),(22900,3279),(22988,3292),(23016,3294),(23100,3304),(23148,3308),(23168,3313),(23232,3319),(23392,3340),(23424,3344),(23580,3363),(23604,3367),(23696,3377),(23832,3396),(23848,3400),(23964,3412),(24052,3426),(24060,3427),(24120,3433),(24280,3451),(24304,3457),(24448,3474),(24584,3493),(24652,3503),(24772,3519),(24852,3529),(24988,3548),(25068,3560),(25108,3566),(25268,3591),(25356,3603),(25484,3618),(25512,3624),(25752,3654),(25772,3656),(25980,3685),(26256,3716),(26364,3730)]
theorem paidJ117K2 : PrimeHeightJob row job117 (job117.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K2
def capsJ117K3 : List (ℕ×ℕ) := [(21780,3128),(21924,3148),(22064,3168),(22208,3184),(22292,3196),(22332,3202),(22456,3218),(22556,3237),(22684,3250),(22824,3270),(22900,3279),(22988,3292),(23100,3304),(23232,3319),(23392,3340),(23492,3351),(23580,3363),(23696,3377),(23832,3396),(23964,3412),(24120,3433),(24220,3444)]
theorem paidJ117K3 : PrimeHeightJob row job117 (job117.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K3
def capsJ118K0 : List (ℕ×ℕ) := [(19956,2891),(20076,2901),(20172,2917),(20280,2933),(20376,2948),(20484,2960),(20508,2964),(20568,2971),(20656,2983),(20764,2993),(20836,3005),(20888,3012),(21032,3028),(21064,3032),(21180,3046),(21196,3050),(21260,3057),(21292,3062),(21376,3074),(21408,3080),(21480,3089),(21492,3093),(21536,3099),(21560,3102),(21608,3107),(21640,3110),(21724,3120),(21740,3122),(21816,3133),(21908,3145),(21924,3148),(21992,3158),(22012,3162),(22064,3168),(22092,3171),(22164,3179),(22208,3184),(22292,3196),(22332,3202),(22420,3212),(22432,3214),(22476,3221),(22592,3240),(22604,3243),(22712,3254),(22716,3255),(22824,3270),(22840,3273),(22860,3274),(23016,3294),(23068,3301),(23232,3319),(23280,3329),(23480,3349),(23492,3351),(23696,3377),(23964,3412),(24120,3433)]
theorem paidJ118K0 : PrimeHeightJob row job118 (job118.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K0
def capsJ118K1 : List (ℕ×ℕ) := [(18340,2669),(18452,2682),(18572,2699),(18660,2713),(18700,2717),(18800,2727),(18824,2732),(18844,2735),(18892,2745),(18960,2756),(18988,2761),(19008,2763),(19056,2767),(19108,2770),(19160,2774),(19192,2781),(19200,2782),(19296,2798),(19324,2800),(19348,2804),(19372,2808),(19404,2811),(19448,2819),(19452,2820),(19464,2824),(19472,2826),(19488,2829),(19504,2831),(19528,2833),(19540,2835),(19564,2837),(19568,2838),(19620,2843),(19624,2844),(19664,2850),(19696,2854),(19700,2855),(19712,2857),(19780,2864),(19800,2865),(19856,2873),(19868,2874),(19900,2881),(19904,2882),(19920,2884),(19932,2886),(19956,2891),(20020,2893),(20040,2896),(20044,2898),(20076,2901),(20104,2908),(20132,2911),(20140,2913),(20152,2914),(20160,2915),(20172,2917),(20208,2923),(20244,2927),(20280,2933),(20300,2936),(20316,2940),(20356,2944),(20376,2948),(20400,2951),(20416,2953),(20420,2954),(20424,2955),(20480,2959),(20484,2960),(20500,2962),(20540,2966),(20544,2967),(20548,2968),(20568,2971),(20584,2974),(20612,2977),(20700,2986),(20744,2990),(20764,2993),(20832,3004),(20856,3008),(20916,3013),(20932,3017),(20964,3021),(20992,3023),(21072,3035),(21180,3046),(21196,3050),(21260,3057),(21292,3062),(21360,3071),(21364,3073),(21492,3093),(21536,3099),(21676,3114),(21740,3122),(21864,3139),(22064,3168),(22128,3175)]
theorem paidJ118K1 : PrimeHeightJob row job118 (job118.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K1
def capsJ118K2 : List (ℕ×ℕ) := [(18004,2624),(18128,2638),(18244,2656),(18340,2669),(18384,2674),(18452,2682),(18484,2685),(18504,2688),(18572,2699),(18604,2703),(18700,2717),(18732,2719),(18736,2720),(18840,2734),(18856,2737),(18908,2748),(18932,2752),(18956,2755),(18984,2759),(19008,2763),(19108,2770),(19200,2782),(19212,2785),(19228,2788),(19256,2790),(19280,2796),(19296,2798),(19356,2806),(19404,2811),(19428,2817),(19440,2818),(19468,2825),(19472,2826),(19480,2828),(19488,2829),(19524,2832),(19528,2833),(19564,2837),(19596,2841),(19620,2843),(19664,2850),(19688,2853),(19712,2857),(19740,2859),(19748,2862),(19780,2864),(19800,2865),(19856,2873),(19868,2874),(19900,2881),(19932,2886),(19940,2888),(20020,2893),(20024,2894),(20092,2906),(20160,2915),(20208,2923),(20272,2932),(20280,2933)]
theorem paidJ118K2 : PrimeHeightJob row job118 (job118.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K2
def capsJ119K0 : List (ℕ×ℕ) := [(16784,2461),(16860,2470),(16912,2480),(16976,2489),(17008,2492),(17048,2499),(17080,2502),(17128,2507),(17148,2510),(17240,2520),(17296,2528),(17332,2534),(17368,2538),(17436,2547),(17444,2549),(17500,2556),(17524,2560),(17560,2563),(17576,2565),(17632,2572),(17648,2576),(17692,2583),(17712,2587),(17736,2591),(17764,2594),(17772,2596),(17776,2597),(17800,2599),(17848,2605),(17904,2610),(17912,2612),(17932,2616),(17964,2617),(18000,2622),(18028,2626),(18032,2628),(18072,2632),(18104,2635),(18112,2637),(18156,2642),(18160,2644),(18192,2650),(18228,2654),(18240,2655),(18280,2661),(18300,2664),(18336,2668),(18380,2673),(18416,2675),(18424,2676),(18440,2679),(18484,2685),(18504,2688),(18528,2692),(18552,2697),(18588,2701),(18604,2703),(18612,2704),(18636,2708),(18640,2709),(18660,2713),(18736,2720),(18760,2724),(18800,2727),(18808,2729),(18856,2737),(18864,2741),(18868,2742),(18884,2744),(18924,2750),(18928,2751),(18972,2758),(18984,2759),(18996,2762),(19056,2767),(19068,2769),(19128,2772),(19160,2774),(19164,2775),(19224,2786),(19272,2793),(19280,2796),(19356,2806),(19392,2810),(19452,2820),(19540,2835),(19576,2839),(19644,2848),(19668,2851),(19772,2863),(19896,2880),(19932,2886)]
theorem paidJ119K0 : PrimeHeightJob row job119 (job119.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K0
def capsJ119K2 : List (ℕ×ℕ) := [(14884,2207),(14924,2213),(14992,2221),(15040,2229),(15068,2235),(15108,2238),(15116,2239),(15192,2246),(15204,2248),(15236,2253),(15272,2258),(15292,2261),(15316,2263),(15332,2266),(15404,2275),(15420,2276),(15468,2285),(15484,2286),(15532,2291),(15556,2294),(15576,2297),(15592,2302),(15672,2308),(15680,2310),(15736,2319),(15756,2321),(15760,2323),(15780,2325),(15844,2335),(15868,2338),(15888,2342),(15896,2344),(15924,2347),(15948,2352),(15972,2353),(16036,2360),(16052,2364),(16092,2369),(16104,2370),(16140,2373),(16144,2374),(16156,2376),(16172,2377),(16176,2378),(16204,2384),(16228,2388),(16244,2390),(16252,2391),(16300,2395),(16312,2398),(16328,2400),(16388,2406),(16432,2413),(16440,2414),(16456,2418),(16500,2422),(16528,2427),(16548,2429),(16596,2435),(16608,2438),(16616,2439),(16668,2447),(16696,2451),(16756,2456),(16812,2464),(16840,2468),(16920,2481),(16984,2491),(17072,2500)]
theorem paidJ119K2 : PrimeHeightJob row job119 (job119.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K2
def capsJ120K1 : List (ℕ×ℕ) := [(12964,1942),(13024,1948),(13080,1955),(13144,1964),(13148,1965),(13180,1972),(13200,1975),(13216,1977),(13292,1983),(13344,1991),(13356,1994),(13380,1998),(13440,2005),(13476,2009),(13480,2010),(13500,2014),(13552,2020),(13584,2023),(13612,2028),(13648,2032),(13664,2035),(13684,2038),(13692,2041),(13716,2045),(13744,2048),(13780,2052),(13808,2055),(13824,2058),(13836,2059),(13844,2060),(13876,2065),(13896,2067),(13924,2071),(13952,2074),(13960,2076),(13972,2078),(13980,2079),(14016,2084),(14020,2085),(14044,2089),(14068,2091),(14076,2092),(14080,2094),(14104,2097),(14124,2100),(14128,2101),(14144,2102),(14172,2104),(14180,2105),(14204,2109),(14212,2110),(14220,2111),(14228,2113),(14240,2115),(14260,2118),(14288,2119),(14324,2125),(14336,2127),(14340,2128),(14364,2130),(14368,2132),(14404,2137),(14440,2143),(14460,2146),(14472,2149),(14508,2154),(14520,2156),(14552,2161),(14564,2162),(14572,2164),(14592,2167),(14604,2169),(14644,2172),(14656,2173),(14676,2175),(14684,2177),(14700,2179),(14772,2188),(14784,2190),(14796,2193),(14852,2201),(14872,2205),(14908,2210),(14916,2211),(14928,2214),(14980,2219),(14988,2220),(15008,2225),(15028,2228),(15040,2229),(15096,2237),(15168,2244),(15208,2250),(15236,2253),(15264,2256),(15328,2265),(15384,2272),(15420,2276),(15520,2289),(15624,2304)]
theorem paidJ120K1 : PrimeHeightJob row job120 (job120.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K1
def capsJ121K0 : List (ℕ×ℕ) := [(11912,1793),(11952,1802),(12020,1808),(12084,1818),(12184,1828),(12212,1834),(12268,1842),(12276,1843),(12324,1850),(12356,1857),(12360,1858),(12400,1864),(12452,1869),(12456,1870),(12488,1875),(12504,1878),(12508,1879),(12516,1880),(12520,1882),(12528,1883),(12544,1884),(12564,1886),(12600,1889),(12604,1890),(12620,1894),(12628,1896),(12668,1899),(12684,1902),(12700,1905),(12740,1907),(12760,1912),(12780,1915),(12812,1918),(12828,1922),(12852,1924),(12888,1928),(12900,1929),(12924,1933),(12948,1937),(12956,1940),(12964,1942),(12984,1944),(13020,1947),(13028,1949),(13064,1953),(13096,1959),(13144,1964),(13172,1969),(13176,1971),(13200,1975),(13240,1980),(13248,1981),(13312,1986),(13368,1997),(13440,2005),(13516,2016),(13600,2027)]
theorem paidJ121K0 : PrimeHeightJob row job121 (job121.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K0
def capsJ123K5 : List (ℕ×ℕ) := [(5806,920),(5856,925),(5910,934),(5976,944),(6045,954),(6092,960),(6119,965),(6172,969),(6246,979),(6308,990),(6336,994),(6410,1004),(6470,1013),(6484,1019),(6560,1029)]
theorem paidJ123K5 : PrimeHeightJob row job123 (job123.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K5 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K5.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K5
def capsJ124K0 : List (ℕ×ℕ) := [(5496,875),(5556,881),(5616,889),(5670,897),(5732,908),(5738,910),(5762,913),(5796,918),(5836,924),(5880,929),(5882,930),(5944,937),(5966,942),(6002,947),(6054,955),(6060,956),(6136,966),(6230,978),(6330,993)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
def capsJ124K1 : List (ℕ×ℕ) := [(5046,812),(5090,817),(5136,824),(5190,832),(5261,841),(5282,845),(5312,851),(5324,852),(5348,855),(5396,862),(5450,869),(5468,872),(5534,878),(5592,885),(5622,891),(5720,905),(5808,921),(5912,935),(5999,947)]
theorem paidJ124K1 : PrimeHeightJob row job124 (job124.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K1 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K1.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K1
end ClosedCusp.HighWheel.CommonWheel265At0

namespace ClosedCusp.HighWheel.CommonWheel265At0
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(117,2),(117,3),(118,0),(118,1),(118,2),(119,0),(119,2),(120,1),(121,0),(123,5),(124,0),(124,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K0
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K2
  rcases hp with rfl | hp
  · have e : job120=b := Option.some.inj jb
    subst b
    change job120.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ120K1
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K0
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
  subst pair
  have e : job124=b := Option.some.inj jb
  subst b
  change job124.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ124K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel265At0

namespace ClosedCusp.HighWheel.CommonWheel265At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row265
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ124K2 : List (ℕ×ℕ) := [(4790,773),(4806,777),(4822,779),(4846,782),(4890,786),(4928,793),(4960,799),(4996,804),(5010,806),(5026,808),(5040,810),(5042,811),(5066,813),(5090,817),(5124,821),(5138,825),(5180,829),(5192,833),(5222,835),(5250,839),(5266,842),(5299,849),(5348,855),(5396,862),(5462,870),(5492,874)]
theorem paidJ124K2 : PrimeHeightJob row job124 (job124.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K2
def capsJ125K0 : List (ℕ×ℕ) := [(4643,750),(4690,757),(4734,765),(4772,770),(4790,773),(4806,777),(4842,781),(4890,786),(4896,788),(4944,794),(4950,796),(4956,797),(4972,801),(4980,802),(5004,805),(5026,808),(5040,810),(5082,816),(5112,819),(5130,823),(5184,830),(5234,837)]
theorem paidJ125K0 : PrimeHeightJob row job125 (job125.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K0
def capsJ125K1 : List (ℕ×ℕ) := [(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4436,720),(4442,723),(4451,724),(4458,725),(4470,726),(4494,728),(4508,732),(4536,734),(4570,739),(4626,745),(4640,749),(4656,754),(4712,759),(4714,760),(4746,768),(4776,771),(4790,773),(4822,779),(4838,780),(4896,788),(4958,798),(5026,808),(5032,809)]
theorem paidJ125K1 : PrimeHeightJob row job125 (job125.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K1
def capsJ125K2 : List (ℕ×ℕ) := [(3970,648),(3976,651),(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4618,743)]
theorem paidJ125K2 : PrimeHeightJob row job125 (job125.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K2
def capsJ126K0 : List (ℕ×ℕ) := [(3894,635),(3920,640),(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4321,700)]
theorem paidJ126K0 : PrimeHeightJob row job126 (job126.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K0
def capsJ126K1 : List (ℕ×ℕ) := [(3572,590),(3586,593),(3612,594),(3648,600),(3680,606),(3714,611),(3736,613),(3766,617),(3792,622),(3820,626),(3842,629),(3872,631),(3912,638),(3962,646),(3972,649),(3998,654),(4036,660),(4052,663),(4070,666),(4106,671),(4164,678),(4230,687)]
theorem paidJ126K1 : PrimeHeightJob row job126 (job126.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K1 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K1
def capsJ126K2 : List (ℕ×ℕ) := [(3312,549),(3342,555),(3354,559),(3360,560),(3372,561),(3389,563),(3394,564),(3416,567),(3438,570),(3444,571),(3446,572),(3458,574),(3500,576),(3510,578),(3516,580),(3526,583),(3542,585),(3566,589),(3572,590),(3578,592),(3586,593),(3618,595),(3632,598),(3656,601),(3666,603),(3684,607),(3700,608),(3716,612),(3750,615),(3761,617),(3796,623),(3872,631),(3878,632)]
theorem paidJ126K2 : PrimeHeightJob row job126 (job126.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K2
def capsJ127K0 : List (ℕ×ℕ) := [(3282,546),(3320,550),(3347,556),(3354,559),(3372,561),(3394,564),(3416,567),(3428,569),(3444,571),(3458,574),(3500,576),(3510,578),(3526,583),(3546,586),(3566,589),(3572,590)]
theorem paidJ127K0 : PrimeHeightJob row job127 (job127.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K0 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K0.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K0
def capsJ127K1 : List (ℕ×ℕ) := [(3024,505),(3056,509),(3072,511),(3086,513),(3126,519),(3131,520),(3140,523),(3152,526),(3156,527),(3158,528),(3161,529),(3170,530),(3182,532),(3186,533),(3204,534),(3210,535),(3212,536),(3216,537),(3236,539),(3240,540),(3246,541),(3260,542),(3262,543),(3276,544),(3278,545),(3282,546),(3312,549),(3320,550),(3324,551),(3332,552),(3334,553),(3347,556),(3354,559),(3360,560),(3372,561),(3376,562),(3394,564),(3410,566),(3416,567),(3428,569),(3444,571),(3446,572),(3458,574),(3493,576),(3500,576),(3510,578),(3516,580),(3542,585),(3566,589)]
theorem paidJ127K1 : PrimeHeightJob row job127 (job127.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K1
def capsJ127K2 : List (ℕ×ℕ) := [(2762,465),(2780,468),(2802,471),(2826,475),(2846,479),(2880,482),(2910,486),(2928,488),(2946,491),(2982,496),(3010,503),(3034,506),(3048,507),(3086,513),(3126,519),(3131,520),(3158,528),(3182,532),(3212,536),(3260,542)]
theorem paidJ127K2 : PrimeHeightJob row job127 (job127.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K2
def capsJ127K3 : List (ℕ×ℕ) := [(2736,461),(2762,465),(2792,469),(2826,475),(2840,478),(2870,480),(2906,485),(2946,491),(2986,498)]
theorem paidJ127K3 : PrimeHeightJob row job127 (job127.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K3 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K3.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K3
def capsJ128K0 : List (ℕ×ℕ) := [(2532,430),(2556,433),(2586,437),(2604,442),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2948,492)]
theorem paidJ128K0 : PrimeHeightJob row job128 (job128.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K0
end ClosedCusp.HighWheel.CommonWheel265At12

namespace ClosedCusp.HighWheel.CommonWheel265At12
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(124,2),(125,0),(125,1),(125,2),(126,0),(126,1),(126,2),(127,0),(127,1),(127,2),(127,3),(128,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job124=b := Option.some.inj jb
    subst b
    change job124.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ124K2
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
  subst pair
  have e : job128=b := Option.some.inj jb
  subst b
  change job128.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ128K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel265At12

namespace ClosedCusp.HighWheel.CommonWheel265At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row265
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ128K1 : List (ℕ×ℕ) := [(2326,395),(2342,398),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2736,461)]
theorem paidJ128K1 : PrimeHeightJob row job128 (job128.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K1
def capsJ128K2 : List (ℕ×ℕ) := [(2256,385),(2274,387),(2296,390),(2322,394),(2342,398),(2370,402),(2390,406),(2436,410),(2476,418),(2496,425),(2507,428)]
theorem paidJ128K2 : PrimeHeightJob row job128 (job128.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K2
def capsJ129K0 : List (ℕ×ℕ) := [(2126,366),(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2436,410)]
theorem paidJ129K0 : PrimeHeightJob row job129 (job129.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K0
def capsJ131K2 : List (ℕ×ℕ) := [(1286,226),(1304,228),(1322,231),(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257),(1488,259)]
theorem paidJ131K2 : PrimeHeightJob row job131 (job131.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K2
def capsJ132K0 : List (ℕ×ℕ) := [(1284,225),(1304,228),(1332,232),(1362,237),(1376,241)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(1180,207),(1194,210),(1212,213),(1230,216),(1248,219),(1268,223),(1286,226),(1314,229),(1344,234),(1370,240)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
def capsJ132K2 : List (ℕ×ℕ) := [(1070,190),(1080,191),(1092,193),(1106,195),(1122,198),(1134,201),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1251,220)]
theorem paidJ132K2 : PrimeHeightJob row job132 (job132.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K2
def capsJ132K3 : List (ℕ×ℕ) := [(1068,189),(1080,191),(1092,193),(1106,195),(1122,198),(1134,201),(1148,203)]
theorem paidJ132K3 : PrimeHeightJob row job132 (job132.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K3
def capsJ133K0 : List (ℕ×ℕ) := [(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202)]
theorem paidJ133K0 : PrimeHeightJob row job133 (job133.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K0
def capsJ133K1 : List (ℕ×ℕ) := [(902,163),(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1050,187)]
theorem paidJ133K1 : PrimeHeightJob row job133 (job133.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K1
def capsJ133K2 : List (ℕ×ℕ) := [(886,160),(900,162),(912,165),(932,167),(952,170),(962,172)]
theorem paidJ133K2 : PrimeHeightJob row job133 (job133.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K2
def capsJ134K0 : List (ℕ×ℕ) := [(828,151),(838,152),(848,154),(852,155),(860,156),(872,158),(886,160),(900,162),(912,165),(932,167),(941,169)]
theorem paidJ134K0 : PrimeHeightJob row job134 (job134.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K0
end ClosedCusp.HighWheel.CommonWheel265At24

namespace ClosedCusp.HighWheel.CommonWheel265At24
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(128,1),(128,2),(129,0),(131,2),(132,0),(132,1),(132,2),(132,3),(133,0),(133,1),(133,2),(134,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job129=b := Option.some.inj jb
    subst b
    change job129.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ129K0
  rcases hp with rfl | hp
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K2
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
  subst pair
  have e : job134=b := Option.some.inj jb
  subst b
  change job134.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ134K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel265At24

namespace ClosedCusp.HighWheel.CommonWheel265At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row265
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ134K1 : List (ℕ×ℕ) := [(762,139),(770,141),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ134K2 : List (ℕ×ℕ) := [(726,133),(732,134),(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(810,147)]
theorem paidJ134K2 : PrimeHeightJob row job134 (job134.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K2
def capsJ135K0 : List (ℕ×ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
def capsJ135K1 : List (ℕ×ℕ) := [(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(744,136)]
theorem paidJ135K1 : PrimeHeightJob row job135 (job135.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K1
def capsJ135K2 : List (ℕ×ℕ) := [(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126)]
theorem paidJ135K2 : PrimeHeightJob row job135 (job135.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K2
def capsJ136K0 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(641,118)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ136K1 : List (ℕ×ℕ) := [(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(625,116)]
theorem paidJ136K1 : PrimeHeightJob row job136 (job136.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K1
def capsJ136K2 : List (ℕ×ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(571,108)]
theorem paidJ136K2 : PrimeHeightJob row job136 (job136.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K2
def capsJ137K0 : List (ℕ×ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ137K1 : List (ℕ×ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(523,99)]
theorem paidJ137K1 : PrimeHeightJob row job137 (job137.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K1
def capsJ137K2 : List (ℕ×ℕ) := [(422,80),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91)]
theorem paidJ137K2 : PrimeHeightJob row job137 (job137.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K2
def capsJ137K3 : List (ℕ×ℕ) := [(420,79),(426,81),(432,82),(440,84)]
theorem paidJ137K3 : PrimeHeightJob row job137 (job137.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K3
end ClosedCusp.HighWheel.CommonWheel265At36

namespace ClosedCusp.HighWheel.CommonWheel265At36
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(134,1),(134,2),(135,0),(135,1),(135,2),(136,0),(136,1),(136,2),(137,0),(137,1),(137,2),(137,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job137=b := Option.some.inj jb
  subst b
  change job137.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ137K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel265At36

namespace ClosedCusp.HighWheel.CommonWheel265At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row265
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ138K0 : List (ℕ×ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(438,83)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
def capsJ138K1 : List (ℕ×ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ138K1 : PrimeHeightJob row job138 (job138.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K1
def capsJ138K2 : List (ℕ×ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71)]
theorem paidJ138K2 : PrimeHeightJob row job138 (job138.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K2
def capsJ139K0 : List (ℕ×ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ139K1 : List (ℕ×ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(341,66)]
theorem paidJ139K1 : PrimeHeightJob row job139 (job139.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K1
def capsJ139K2 : List (ℕ×ℕ) := [(288,57),(296,58),(304,60),(310,61)]
theorem paidJ139K2 : PrimeHeightJob row job139 (job139.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K2
def capsJ140K0 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(300,59)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ140K1 : List (ℕ×ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(285,57)]
theorem paidJ140K1 : PrimeHeightJob row job140 (job140.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K1
def capsJ140K2 : List (ℕ×ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(263,53)]
theorem paidJ140K2 : PrimeHeightJob row job140 (job140.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K2
def capsJ141K0 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(247,51)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(212,44),(216,45),(218,46),(230,47),(240,48)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ141K2 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(222,47)]
theorem paidJ141K2 : PrimeHeightJob row job141 (job141.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K2
end ClosedCusp.HighWheel.CommonWheel265At48

namespace ClosedCusp.HighWheel.CommonWheel265At48
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(138,0),(138,1),(138,2),(139,0),(139,1),(139,2),(140,0),(140,1),(140,2),(141,0),(141,1),(141,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K0
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K1
  subst pair
  have e : job141=b := Option.some.inj jb
  subst b
  change job141.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ141K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel265At48

namespace ClosedCusp.HighWheel.CommonWheel265At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row265
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ142K0 : List (ℕ×ℕ) := [(196,41),(200,42),(205,43)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ142K1 : List (ℕ×ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(202,43)]
theorem paidJ142K1 : PrimeHeightJob row job142 (job142.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K1
def capsJ142K2 : List (ℕ×ℕ) := [(162,35),(168,36),(176,37),(186,39)]
theorem paidJ142K2 : PrimeHeightJob row job142 (job142.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K2
def capsJ142K3 : List (ℕ×ℕ) := [(162,35),(168,36),(170,37)]
theorem paidJ142K3 : PrimeHeightJob row job142 (job142.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K3
def capsJ143K0 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(152,32),(155,33)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ143K2 : List (ℕ×ℕ) := [(136,29),(140,30),(143,31)]
theorem paidJ143K2 : PrimeHeightJob row job143 (job143.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K2
def capsJ144K0 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(139,30)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ144K1 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27),(130,28)]
theorem paidJ144K1 : PrimeHeightJob row job144 (job144.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K1
def capsJ144K2 : List (ℕ×ℕ) := [(110,24),(114,25),(119,26)]
theorem paidJ144K2 : PrimeHeightJob row job144 (job144.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K2
def capsJ145K0 : List (ℕ×ℕ) := [(110,24),(114,25),(115,26)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
end ClosedCusp.HighWheel.CommonWheel265At60

namespace ClosedCusp.HighWheel.CommonWheel265At60
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(142,0),(142,1),(142,2),(142,3),(143,0),(143,1),(143,2),(144,0),(144,1),(144,2),(145,0),(145,1)]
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
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K0
  subst pair
  have e : job145=b := Option.some.inj jb
  subst b
  change job145.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ145K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel265At60

namespace ClosedCusp.HighWheel.CommonWheel265At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row265
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ145K2 : List (ℕ×ℕ) := [(94,22),(100,23)]
theorem paidJ145K2 : PrimeHeightJob row job145 (job145.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K2
def capsJ146K0 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ146K0 : PrimeHeightJob row job146 (job146.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K0
def capsJ157K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K0 : PrimeHeightJob row job157 (job157.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K0
def capsJ157K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K1 : PrimeHeightJob row job157 (job157.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K1
def capsJ157K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ157K2 : PrimeHeightJob row job157 (job157.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 268 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K2
end ClosedCusp.HighWheel.CommonWheel265At72

namespace ClosedCusp.HighWheel.CommonWheel265At72
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(145,2),(146,0),(157,0),(157,1),(157,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K2
  rcases hp with rfl | hp
  · have e : job146=b := Option.some.inj jb
    subst b
    change job146.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ146K0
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
end ClosedCusp.HighWheel.CommonWheel265At72

namespace ClosedCusp.CommonWheel265All
open LegendreP2.Skeleton ActualS8Row265
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel265At0.indices, HighWheel.CommonWheel265At12.indices, HighWheel.CommonWheel265At24.indices, HighWheel.CommonWheel265At36.indices, HighWheel.CommonWheel265At48.indices, HighWheel.CommonWheel265At60.indices, HighWheel.CommonWheel265At72.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel265At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel265At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel265At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel265At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel265At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel265At60.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel265At72.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel265All
