import RowWheel
import S8.RealRows.ActualS8Row258
import Caps67u4
import Caps73u4
import CapsGroup109
import CapsGroup113
import CapsGroup127
import S8.RealRows.Remainder
import CapsGroup97
import Caps67u1
import Caps73u1
namespace ClosedCusp.HighWheel.CommonWheel258At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ82K1 : List (ℕ×ℕ) := [(20500,2962),(20744,2990),(20992,3023),(21292,3062),(21560,3102),(21864,3139),(22208,3184),(22556,3237),(22976,3290),(23260,3325),(23444,3347),(23492,3351),(23644,3374),(23820,3395),(23848,3400),(24060,3427),(24304,3457),(24620,3495),(24852,3529),(25108,3566),(25448,3614),(25772,3656),(26088,3697),(26532,3753),(26948,3805),(27332,3858)]
theorem paidJ82K1 : PrimeHeightJob row job82 (job82.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K1
def capsJ82K2 : List (ℕ×ℕ) := [(19940,2888),(20160,2915),(20372,2947),(20616,2978),(20916,3013),(21260,3057),(21608,3107),(21992,3158),(22432,3214),(22592,3240),(22716,3255),(22860,3274),(22900,3279),(23016,3294),(23132,3306),(23232,3319),(23492,3351),(23696,3377),(23964,3412),(24304,3457),(24652,3503),(24996,3550),(25356,3603),(25772,3656),(26256,3716),(26364,3730)]
theorem paidJ82K2 : PrimeHeightJob row job82 (job82.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K2
def capsJ82K3 : List (ℕ×ℕ) := [(18868,2742),(19068,2769),(19308,2799),(19528,2833),(19800,2865),(20092,2906),(20376,2948),(20744,2990),(21136,3043),(21376,3074),(21492,3093),(21560,3102),(21664,3113),(21816,3133),(21992,3158),(22020,3163),(22208,3184),(22432,3214),(22472,3220),(22676,3249),(22900,3279),(23168,3313),(23520,3355),(23848,3400),(24288,3452),(24756,3518),(25232,3584),(25752,3654)]
theorem paidJ82K3 : PrimeHeightJob row job82 (job82.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K3
def capsJ82K4 : List (ℕ×ℕ) := [(18112,2637),(18284,2662),(18484,2685),(18704,2718),(18868,2742),(19160,2774),(19440,2818),(19688,2853),(19956,2891),(20272,2932),(20544,2967),(20632,2981),(20768,2994),(20916,3013),(21068,3034),(21260,3057),(21404,3079),(21596,3105),(21816,3133),(21992,3158),(22180,3182),(22452,3217),(22680,3249),(22972,3289),(23232,3319),(23628,3371),(24060,3427),(24220,3444)]
theorem paidJ82K4 : PrimeHeightJob row job82 (job82.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ82K4 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ82K4.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job82 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ82K4
def capsJ83K0 : List (ℕ×ℕ) := [(17796,2598),(17972,2619),(18164,2645),(18384,2674),(18624,2705),(18860,2740),(19168,2776),(19452,2820),(19760,2863),(20104,2908),(20152,2914),(20244,2927),(20316,2940),(20400,2951),(20480,2959),(20500,2962),(20616,2978),(20764,2993),(20924,3015),(21072,3035),(21280,3060),(21480,3089),(21724,3120),(21980,3155),(22208,3184),(22480,3222),(22760,3262),(23132,3306),(23260,3325)]
theorem paidJ83K0 : PrimeHeightJob row job83 (job83.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K0
def capsJ83K1 : List (ℕ×ℕ) := [(17332,2534),(17500,2556),(17684,2581),(17900,2609),(18132,2639),(18416,2675),(18700,2717),(18984,2759),(19324,2800),(19576,2839),(19664,2850),(19748,2862),(19868,2874),(19956,2891),(20068,2900),(20076,2901),(20204,2922),(20316,2940),(20448,2957),(20612,2977),(20808,3000),(21032,3028),(21292,3062),(21536,3099),(21816,3133),(22128,3175),(22476,3221),(22824,3270)]
theorem paidJ83K1 : PrimeHeightJob row job83 (job83.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K1
def capsJ83K2 : List (ℕ×ℕ) := [(16840,2468),(16968,2487),(17104,2506),(17280,2526),(17460,2551),(17668,2579),(17904,2610),(18160,2644),(18452,2682),(18760,2724),(19008,2763),(19108,2770),(19120,2771),(19212,2785),(19324,2800),(19428,2817),(19464,2824),(19504,2831),(19524,2832),(19628,2845),(19740,2859),(19884,2877),(20044,2898),(20200,2921),(20356,2944),(20544,2967),(20764,2993),(21004,3026),(21280,3060),(21560,3102),(21864,3139),(22164,3179)]
theorem paidJ83K2 : PrimeHeightJob row job83 (job83.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K2
def capsJ83K3 : List (ℕ×ℕ) := [(15896,2344),(16028,2358),(16176,2378),(16348,2401),(16524,2426),(16708,2453),(16912,2480),(17148,2510),(17404,2543),(17692,2583),(18004,2624),(18028,2626),(18112,2637),(18220,2653),(18340,2669),(18416,2675),(18496,2686),(18640,2709),(18816,2730),(18840,2734),(18960,2756),(19168,2776),(19372,2808),(19564,2837),(19800,2865),(20068,2900),(20312,2939),(20584,2974),(20924,3015),(21292,3062),(21520,3098)]
theorem paidJ83K3 : PrimeHeightJob row job83 (job83.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K3
def capsJ83K4 : List (ℕ×ℕ) := [(15116,2239),(15240,2254),(15396,2273),(15560,2295),(15736,2319),(15920,2346),(16092,2369),(16308,2397),(16576,2432),(16868,2472),(17080,2502),(17196,2514),(17208,2515),(17316,2531),(17436,2547),(17576,2565),(17712,2587),(17864,2606),(17924,2614),(18032,2628),(18228,2654),(18452,2682),(18688,2716),(18924,2750),(19192,2781),(19452,2820),(19772,2863),(20128,2910),(20312,2939)]
theorem paidJ83K4 : PrimeHeightJob row job83 (job83.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ83K4 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ83K4.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job83 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ83K4
def capsJ84K0 : List (ℕ×ℕ) := [(15052,2231),(15204,2248),(15360,2270),(15556,2294),(15760,2323),(15972,2353),(16212,2385),(16496,2421),(16808,2463),(17016,2494),(17128,2507),(17264,2524),(17404,2543),(17576,2565),(17732,2590),(17916,2613),(18132,2639),(18340,2669),(18572,2699),(18856,2737),(19184,2778),(19280,2796)]
theorem paidJ84K0 : PrimeHeightJob row job84 (job84.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K0
def capsJ84K1 : List (ℕ×ℕ) := [(14656,2173),(14788,2192),(14916,2211),(15040,2229),(15208,2250),(15404,2275),(15624,2304),(15848,2336),(16104,2370),(16408,2409),(16548,2429),(16632,2442),(16732,2454),(16860,2470),(16940,2483),(16968,2487),(17080,2502),(17244,2521),(17428,2545),(17640,2573),(17840,2604),(18096,2633),(18368,2671),(18640,2709),(18932,2752),(19184,2779)]
theorem paidJ84K1 : PrimeHeightJob row job84 (job84.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K1
def capsJ84K2 : List (ℕ×ℕ) := [(14252,2117),(14388,2135),(14520,2156),(14676,2175),(14848,2199),(15008,2225),(15204,2248),(15428,2278),(15692,2312),(15948,2352),(16060,2366),(16148,2375),(16228,2388),(16328,2400),(16440,2414),(16500,2422),(16560,2431),(16676,2449),(16828,2466),(16976,2489),(17156,2511),(17360,2536),(17588,2568),(17820,2601),(18108,2636),(18424,2676),(18640,2709)]
theorem paidJ84K2 : PrimeHeightJob row job84 (job84.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K2 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K2.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K2
end ClosedCusp.HighWheel.CommonWheel258At0

namespace ClosedCusp.HighWheel.CommonWheel258At0
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(82,1),(82,2),(82,3),(82,4),(83,0),(83,1),(83,2),(83,3),(83,4),(84,0),(84,1),(84,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
    change job84.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K0
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K1
  subst pair
  have e : job84=b := Option.some.inj jb
  subst b
  change job84.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ84K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel258At0

namespace ClosedCusp.HighWheel.CommonWheel258At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ84K3 : List (ℕ×ℕ) := [(13480,2010),(13612,2028),(13744,2048),(13900,2068),(14044,2089),(14220,2111),(14420,2139),(14604,2169),(14836,2197),(15040,2229),(15168,2244),(15216,2251),(15272,2258),(15316,2263),(15336,2267),(15420,2276),(15520,2289),(15624,2304),(15736,2319),(15848,2336),(15944,2351),(15972,2353),(16012,2357),(16104,2370),(16252,2391),(16432,2413),(16620,2440),(16840,2468),(17072,2500),(17336,2535),(17640,2573),(17940,2617),(18132,2639)]
theorem paidJ84K3 : PrimeHeightJob row job84 (job84.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K3 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K3.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K3
def capsJ84K4 : List (ℕ×ℕ) := [(12744,1909),(12852,1924),(12948,1937),(13088,1957),(13232,1978),(13384,2000),(13584,2023),(13788,2053),(14016,2084),(14244,2116),(14364,2130),(14428,2141),(14476,2150),(14496,2153),(14536,2158),(14596,2168),(14684,2177),(14784,2190),(14872,2205),(14948,2218),(15040,2229),(15148,2241),(15156,2243),(15280,2260),(15444,2279),(15608,2303),(15792,2328),(15988,2355),(16204,2384),(16448,2417),(16708,2453),(16980,2490),(17196,2514)]
theorem paidJ84K4 : PrimeHeightJob row job84 (job84.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K4 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K4.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K4
def capsJ84K5 : List (ℕ×ℕ) := [(12600,1889),(12696,1904),(12816,1919),(12948,1937),(13088,1957),(13232,1978),(13384,2000),(13584,2023),(13788,2053),(14016,2084),(14196,2108),(14244,2116),(14304,2121),(14320,2124),(14396,2136),(14460,2146),(14520,2156),(14580,2165),(14672,2174),(14772,2188),(14860,2203),(14940,2216),(15028,2228),(15148,2241),(15276,2259),(15428,2278),(15588,2301),(15780,2325),(15972,2353),(16172,2377)]
theorem paidJ84K5 : PrimeHeightJob row job84 (job84.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ84K5 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ84K5.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job84 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ84K5
def capsJ85K0 : List (ℕ×ℕ) := [(12360,1858),(12448,1868),(12528,1883),(12620,1894),(12744,1909),(12860,1926),(13004,1945),(13156,1966),(13324,1988),(13508,2015),(13696,2042),(13944,2072),(13992,2081),(14032,2088),(14080,2094),(14128,2101),(14152,2102),(14196,2108),(14288,2119),(14376,2133),(14440,2143),(14508,2154),(14580,2165),(14672,2174),(14784,2190),(14884,2207),(14992,2221),(15108,2238),(15236,2253),(15400,2274),(15576,2297),(15780,2325),(15984,2354)]
theorem paidJ85K0 : PrimeHeightJob row job85 (job85.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ85K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K0
def capsJ85K1 : List (ℕ×ℕ) := [(12052,1812),(12184,1828),(12300,1848),(12420,1865),(12544,1884),(12684,1902),(12852,1924),(13032,1950),(13216,1977),(13440,2005),(13552,2020),(13620,2029),(13684,2038),(13744,2048),(13820,2057),(13892,2066),(13908,2069),(13992,2081),(14080,2094),(14196,2108),(14324,2125),(14440,2143),(14552,2161),(14688,2178),(14848,2199),(15000,2223),(15168,2244),(15364,2271),(15584,2300),(15712,2315)]
theorem paidJ85K1 : PrimeHeightJob row job85 (job85.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ85K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K1
def capsJ85K2 : List (ℕ×ℕ) := [(11392,1724),(11484,1738),(11584,1752),(11708,1768),(11820,1784),(11980,1804),(12184,1828),(12360,1858),(12564,1886),(12808,1917),(12816,1919),(12904,1930),(12980,1943),(13064,1953),(13160,1967),(13248,1981),(13352,1993),(13360,1995),(13484,2011),(13496,2014),(13624,2030),(13768,2051),(13948,2073),(14124,2100),(14336,2127),(14540,2159),(14772,2188),(15004,2224),(15252,2255)]
theorem paidJ85K2 : PrimeHeightJob row job85 (job85.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ85K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K2
def capsJ85K3 : List (ℕ×ℕ) := [(10768,1636),(10848,1649),(10936,1661),(11052,1674),(11140,1692),(11260,1706),(11380,1723),(11528,1743),(11688,1764),(11888,1790),(12104,1821),(12188,1829),(12268,1842),(12340,1854),(12420,1865),(12500,1877),(12600,1889),(12604,1890),(12696,1904),(12752,1911),(12816,1919),(12948,1937),(13080,1955),(13216,1977),(13368,1997),(13552,2020),(13744,2048),(13960,2076),(14212,2110),(14404,2137)]
theorem paidJ85K3 : PrimeHeightJob row job85 (job85.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K3 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ85K3.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K3
def capsJ85K4 : List (ℕ×ℕ) := [(10520,1600),(10644,1616),(10764,1635),(10884,1652),(11040,1672),(11188,1696),(11356,1718),(11536,1744),(11728,1772),(11768,1780),(11812,1783),(11888,1790),(11944,1801),(11952,1802),(12048,1810),(12052,1812),(12124,1826),(12240,1837),(12348,1855),(12464,1871),(12600,1889),(12740,1907),(12908,1931),(13080,1955),(13248,1981),(13472,2008),(13600,2027)]
theorem paidJ85K4 : PrimeHeightJob row job85 (job85.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ85K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ85K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job85 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ85K4
def capsJ86K0 : List (ℕ×ℕ) := [(10476,1595),(10588,1609),(10708,1626),(10836,1645),(10968,1664),(11100,1684),(11256,1705),(11424,1728),(11608,1755),(11740,1775),(11760,1777),(11764,1779),(11812,1783),(11888,1790),(11952,1802),(12048,1810),(12124,1826),(12240,1837),(12348,1855),(12464,1871),(12600,1889),(12740,1907),(12908,1931),(13080,1955),(13248,1981)]
theorem paidJ86K0 : PrimeHeightJob row job86 (job86.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ86K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K0
def capsJ86K1 : List (ℕ×ℕ) := [(10152,1551),(10228,1560),(10328,1572),(10428,1587),(10548,1602),(10680,1621),(10800,1640),(10932,1660),(11076,1680),(11232,1702),(11412,1726),(11428,1730),(11452,1733),(11476,1737),(11508,1740),(11552,1745),(11584,1752),(11604,1754),(11620,1757),(11676,1762),(11720,1770),(11760,1777),(11812,1783),(11896,1791),(11980,1804),(12080,1817),(12200,1832),(12324,1850),(12448,1868),(12544,1884),(12684,1902),(12836,1923),(13012,1946),(13184,1973),(13208,1977)]
theorem paidJ86K1 : PrimeHeightJob row job86 (job86.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ86K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K1
def capsJ86K2 : List (ℕ×ℕ) := [(9632,1475),(9728,1487),(9816,1502),(9932,1515),(10016,1533),(10108,1546),(10228,1560),(10372,1579),(10532,1601),(10712,1626),(10780,1639),(10820,1642),(10844,1648),(10884,1652),(10888,1653),(10912,1658),(10960,1662),(11000,1669),(11056,1675),(11084,1681),(11088,1682),(11132,1689),(11172,1694),(11232,1702),(11288,1710),(11360,1719),(11396,1725),(11428,1730),(11512,1741),(11604,1754),(11708,1768),(11812,1783),(11940,1799),(12088,1819),(12264,1841),(12448,1868),(12620,1894),(12828,1922),(12836,1923)]
theorem paidJ86K2 : PrimeHeightJob row job86 (job86.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ86K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K2
def capsJ86K3 : List (ℕ×ℕ) := [(9072,1400),(9124,1407),(9204,1417),(9280,1429),(9352,1440),(9440,1452),(9552,1466),(9700,1483),(9848,1505),(9988,1529),(10152,1551),(10176,1554),(10220,1559),(10276,1566),(10348,1574),(10356,1576),(10420,1585),(10480,1596),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10960,1662),(11072,1679),(11188,1696),(11308,1714),(11452,1733),(11608,1755),(11764,1779),(11944,1801),(12184,1828)]
theorem paidJ86K3 : PrimeHeightJob row job86 (job86.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K3 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ86K3.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K3
end ClosedCusp.HighWheel.CommonWheel258At12

namespace ClosedCusp.HighWheel.CommonWheel258At12
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(84,3),(84,4),(84,5),(85,0),(85,1),(85,2),(85,3),(85,4),(86,0),(86,1),(86,2),(86,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  rcases hp with rfl | hp
  · have e : job84=b := Option.some.inj jb
    subst b
    change job84.block.steps[5]?=some s at st
    simpa only [st,Option.getD_some] using paidJ84K5
  rcases hp with rfl | hp
  · have e : job85=b := Option.some.inj jb
    subst b
    change job85.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ85K0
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
  subst pair
  have e : job86=b := Option.some.inj jb
  subst b
  change job86.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ86K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel258At12

namespace ClosedCusp.HighWheel.CommonWheel258At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ86K4 : List (ℕ×ℕ) := [(8832,1364),(8872,1371),(8916,1377),(8964,1384),(9000,1392),(9060,1397),(9124,1407),(9204,1417),(9280,1429),(9364,1441),(9456,1454),(9568,1468),(9716,1486),(9888,1509),(9920,1514),(9952,1519),(9972,1525),(9984,1528),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10100,1544),(10112,1547),(10132,1549),(10152,1551),(10168,1553),(10176,1554),(10220,1559),(10276,1566),(10348,1574),(10420,1585),(10480,1596),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10960,1662),(11072,1679),(11188,1696),(11308,1714),(11440,1732)]
theorem paidJ86K4 : PrimeHeightJob row job86 (job86.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ86K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K4
def capsJ86K5 : List (ℕ×ℕ) := [(8724,1347),(8760,1353),(8820,1360),(8864,1369),(8912,1376),(8964,1384),(9000,1392),(9060,1397),(9124,1407),(9204,1417),(9280,1429),(9364,1441),(9456,1454),(9568,1468),(9716,1486),(9780,1496),(9792,1498),(9808,1500),(9820,1503),(9848,1505),(9888,1509),(9932,1515),(9960,1521),(9972,1525),(9984,1528),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10100,1544),(10112,1547),(10132,1549),(10152,1551),(10176,1554),(10220,1559),(10276,1566),(10348,1574),(10420,1585),(10480,1596),(10576,1606),(10672,1619),(10764,1635),(10848,1649),(10960,1662),(11072,1679),(11116,1687)]
theorem paidJ86K5 : PrimeHeightJob row job86 (job86.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ86K5 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ86K5.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job86 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ86K5
def capsJ87K0 : List (ℕ×ℕ) := [(8624,1333),(8712,1345),(8804,1359),(8904,1374),(8984,1389),(9084,1402),(9204,1417),(9328,1436),(9464,1455),(9640,1477),(9664,1479),(9732,1488),(9768,1494),(9792,1498),(9880,1508),(9960,1521),(10016,1533),(10084,1542),(10168,1553),(10272,1565),(10380,1581),(10508,1598),(10664,1618),(10820,1642),(10980,1666)]
theorem paidJ87K0 : PrimeHeightJob row job87 (job87.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ87K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K0
def capsJ87K1 : List (ℕ×ℕ) := [(8188,1273),(8304,1290),(8448,1309),(8616,1331),(8672,1339),(8800,1358),(8912,1376),(8976,1387),(9028,1395),(9060,1397),(9128,1408),(9160,1413),(9196,1416),(9288,1430),(9320,1434),(9368,1442),(9484,1457),(9632,1475),(9716,1486),(9792,1498),(9808,1500),(9900,1511),(9960,1521),(9988,1529),(10080,1540),(10120,1548),(10176,1554),(10220,1559),(10328,1572),(10472,1594),(10624,1613),(10780,1639),(10820,1642)]
theorem paidJ87K1 : PrimeHeightJob row job87 (job87.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K1 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ87K1.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K1
def capsJ87K2 : List (ℕ×ℕ) := [(7692,1200),(7728,1207),(7788,1214),(7856,1223),(7920,1232),(7992,1244),(8064,1255),(8140,1267),(8220,1278),(8320,1291),(8416,1307),(8536,1322),(8608,1329),(8620,1332),(8656,1336),(8688,1341),(8724,1347),(8752,1352),(8792,1356),(8828,1363),(8832,1364),(8856,1367),(8872,1371),(8908,1375),(8948,1381),(8976,1387),(8984,1389),(9000,1392),(9032,1395),(9072,1400),(9092,1404),(9120,1406),(9160,1413),(9224,1420),(9288,1430),(9352,1440),(9424,1449),(9520,1461),(9636,1476),(9768,1494),(9920,1514),(10064,1538),(10216,1558)]
theorem paidJ87K2 : PrimeHeightJob row job87 (job87.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ87K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K2
def capsJ87K3 : List (ℕ×ℕ) := [(7488,1171),(7532,1180),(7604,1187),(7676,1199),(7772,1210),(7864,1225),(7964,1240),(8064,1255),(8176,1271),(8300,1289),(8344,1297),(8372,1298),(8400,1302),(8416,1307),(8444,1308),(8448,1309),(8488,1314),(8528,1320),(8592,1327),(8664,1337),(8724,1347),(8796,1357),(8860,1368),(8916,1377),(8976,1387),(9036,1396),(9120,1406),(9216,1419),(9320,1434),(9432,1450),(9560,1467),(9632,1475)]
theorem paidJ87K3 : PrimeHeightJob row job87 (job87.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K3 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ87K3.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K3
def capsJ87K4 : List (ℕ×ℕ) := [(7300,1148),(7364,1160),(7460,1167),(7596,1185),(7728,1207),(7760,1209),(7864,1225),(7872,1226),(7972,1241),(8076,1257),(8184,1272),(8192,1274),(8248,1283),(8324,1292),(8368,1298),(8404,1304),(8496,1316),(8620,1332),(8668,1338),(8744,1350),(8824,1362),(8832,1364),(8904,1374),(8976,1387),(9052,1397),(9132,1409),(9240,1421),(9336,1438),(9372,1443)]
theorem paidJ87K4 : PrimeHeightJob row job87 (job87.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ87K4 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ87K4.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job87 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ87K4
def capsJ88K0 : List (ℕ×ℕ) := [(7300,1148),(7364,1160),(7460,1167),(7596,1185),(7684,1200),(7728,1207),(7832,1219),(7944,1236),(8052,1254),(8116,1263),(8172,1270),(8232,1280),(8300,1289),(8384,1300),(8480,1313),(8600,1328),(8664,1337),(8732,1349),(8820,1360),(8904,1374),(8976,1387),(9052,1397),(9120,1406)]
theorem paidJ88K0 : PrimeHeightJob row job88 (job88.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K0 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ88K0.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K0
def capsJ88K1 : List (ℕ×ℕ) := [(6876,1084),(6916,1091),(6972,1098),(7024,1107),(7080,1115),(7132,1124),(7192,1132),(7260,1142),(7320,1151),(7392,1161),(7500,1173),(7628,1191),(7676,1199),(7704,1202),(7728,1207),(7776,1211),(7828,1218),(7864,1225),(7920,1232),(7972,1241),(8024,1249),(8076,1257),(8104,1262),(8124,1265),(8188,1273),(8248,1283),(8324,1292),(8404,1304),(8496,1316),(8616,1331),(8744,1350),(8868,1370),(8984,1389),(9092,1404)]
theorem paidJ88K1 : PrimeHeightJob row job88 (job88.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K1 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ88K1.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K1
def capsJ88K2 : List (ℕ×ℕ) := [(6540,1034),(6612,1047),(6692,1059),(6788,1072),(6888,1087),(6892,1088),(6948,1096),(6996,1103),(7008,1105),(7080,1115),(7108,1120),(7148,1126),(7228,1137),(7232,1138),(7236,1139),(7264,1143),(7300,1148),(7312,1150),(7332,1154),(7360,1159),(7404,1163),(7480,1170),(7516,1177),(7576,1182),(7660,1196),(7668,1197),(7704,1202),(7760,1209),(7776,1211),(7828,1218),(7896,1229),(7968,1240),(8020,1247),(8040,1251),(8104,1262),(8116,1263),(8184,1272),(8260,1285),(8344,1297),(8452,1310),(8588,1327)]
theorem paidJ88K2 : PrimeHeightJob row job88 (job88.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ88K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K2
def capsJ88K3 : List (ℕ×ℕ) := [(6360,1009),(6440,1021),(6540,1034),(6640,1051),(6724,1061),(6760,1068),(6792,1073),(6844,1079),(6876,1084),(6972,1098),(7060,1112),(7084,1116),(7132,1124),(7148,1126),(7188,1131),(7240,1140),(7308,1149),(7360,1159),(7464,1168),(7500,1173),(7572,1181),(7592,1184),(7648,1193),(7660,1196),(7716,1205),(7800,1215),(7896,1229),(7992,1244),(8080,1259),(8112,1263)]
theorem paidJ88K3 : PrimeHeightJob row job88 (job88.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K3 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ88K3.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K3
def capsJ88K4 : List (ℕ×ℕ) := [(6180,983),(6264,994),(6348,1007),(6440,1021),(6520,1033),(6552,1036),(6576,1042),(6640,1051),(6648,1053),(6724,1061),(6796,1074),(6876,1084),(6916,1091),(6972,1098),(6976,1099),(7024,1107),(7036,1109),(7080,1115),(7132,1124),(7192,1132),(7256,1141),(7260,1142),(7264,1143),(7268,1145),(7284,1146),(7308,1149),(7320,1151),(7332,1154),(7340,1156),(7348,1157),(7360,1159),(7392,1161),(7428,1166),(7444,1167),(7488,1171),(7572,1181),(7652,1194),(7728,1207),(7832,1219),(7880,1227)]
theorem paidJ88K4 : PrimeHeightJob row job88 (job88.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K4 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ88K4.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K4
end ClosedCusp.HighWheel.CommonWheel258At24

namespace ClosedCusp.HighWheel.CommonWheel258At24
open LegendreP2.Skeleton ActualS8Row258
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
end ClosedCusp.HighWheel.CommonWheel258At24

namespace ClosedCusp.HighWheel.CommonWheel258At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ88K5 : List (ℕ×ℕ) := [(6100,972),(6192,985),(6276,997),(6284,999),(6368,1010),(6448,1022),(6468,1024),(6540,1034),(6612,1047),(6628,1049),(6648,1053),(6676,1056),(6752,1067),(6796,1074),(6844,1079),(6864,1082),(6936,1093),(6980,1100),(7008,1105),(7028,1108),(7036,1109),(7084,1116),(7132,1124),(7156,1128),(7192,1132),(7232,1138),(7236,1139),(7264,1143),(7308,1149),(7340,1156),(7348,1157),(7360,1159),(7392,1161),(7416,1165),(7448,1167),(7468,1169),(7516,1177),(7596,1185),(7656,1195)]
theorem paidJ88K5 : PrimeHeightJob row job88 (job88.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ88K5 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ88K5.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job88 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ88K5
def capsJ89K0 : List (ℕ×ℕ) := [(5820,929),(5860,936),(5916,943),(5988,952),(6040,963),(6100,972),(6160,981),(6232,991),(6312,1003),(6412,1016),(6480,1026),(6500,1029),(6516,1031),(6540,1034),(6556,1037),(6568,1041),(6580,1043),(6588,1045),(6604,1046),(6624,1048),(6628,1049),(6644,1052),(6668,1055),(6692,1059),(6724,1061),(6744,1065),(6760,1068),(6792,1073),(6832,1078),(6872,1083),(6916,1091),(6972,1098),(7024,1107),(7080,1115),(7132,1124),(7192,1132),(7260,1142),(7324,1153),(7404,1163),(7512,1176),(7552,1181)]
theorem paidJ89K0 : PrimeHeightJob row job89 (job89.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ89K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K0
def capsJ89K1 : List (ℕ×ℕ) := [(5508,888),(5588,895),(5676,908),(5772,923),(5836,933),(5880,938),(5896,941),(5988,952),(6000,955),(6060,967),(6112,974),(6144,979),(6204,986),(6248,992),(6268,995),(6336,1006),(6360,1009),(6412,1016),(6468,1024),(6500,1029),(6552,1036),(6580,1043),(6584,1044),(6628,1049),(6676,1056),(6736,1063),(6780,1070),(6796,1074),(6836,1079),(6872,1083),(6944,1095),(7024,1107),(7104,1119),(7192,1132),(7232,1138)]
theorem paidJ89K1 : PrimeHeightJob row job89 (job89.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ89K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K1
def capsJ89K2 : List (ℕ×ℕ) := [(5370,860),(5466,871),(5592,885),(5720,905),(5808,921),(5964,941),(5999,947),(6092,960),(6114,964),(6188,973),(6308,990),(6432,1007),(6534,1025),(6640,1040),(6792,1063),(6852,1073)]
theorem paidJ89K2 : PrimeHeightJob row job89 (job89.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K2
def capsJ89K3 : List (ℕ×ℕ) := [(5250,839),(5328,853),(5426,866),(5558,882),(5710,903),(5842,925),(5944,937),(6021,951),(6114,964),(6256,981),(6402,1003),(6478,1015),(6620,1037),(6658,1046)]
theorem paidJ89K3 : PrimeHeightJob row job89 (job89.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K3
def capsJ89K4 : List (ℕ×ℕ) := [(4958,798),(5040,810),(5130,823),(5238,838),(5352,856),(5472,873),(5544,879),(5646,894),(5738,910),(5775,917),(5856,925),(5976,944),(6114,964),(6278,986),(6456,1012)]
theorem paidJ89K4 : PrimeHeightJob row job89 (job89.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K4
def capsJ89K5 : List (ℕ×ℕ) := [(4690,757),(4746,768),(4806,777),(4892,787),(4974,801),(5082,816),(5186,831),(5250,839),(5310,850),(5366,859),(5450,869),(5454,870),(5558,882),(5686,900),(5806,920),(5944,937),(6092,960)]
theorem paidJ89K5 : PrimeHeightJob row job89 (job89.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K5 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K5.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K5
def capsJ89K6 : List (ℕ×ℕ) := [(4552,737),(4632,747),(4714,760),(4790,773),(4890,786),(4980,802),(5032,809),(5068,814),(5090,817),(5118,820),(5176,828),(5234,837),(5292,847),(5364,857),(5432,867),(5534,878),(5664,896),(5756,912)]
theorem paidJ89K6 : PrimeHeightJob row job89 (job89.block.steps[6]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K6 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K6.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K6
def capsJ89K7 : List (ℕ×ℕ) := [(4412,715),(4452,724),(4500,730),(4566,738),(4640,749),(4714,760),(4790,773),(4890,786),(4896,788),(4924,792),(4956,797),(4980,802),(5010,806),(5042,811),(5082,816),(5130,823),(5184,830),(5250,839),(5310,850),(5370,860),(5450,869),(5558,882),(5592,885)]
theorem paidJ89K7 : PrimeHeightJob row job89 (job89.block.steps[7]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K7 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K7.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K7
def capsJ89K8 : List (ℕ×ℕ) := [(4246,690),(4330,701),(4412,715),(4494,728),(4606,742),(4696,758),(4714,760),(4734,765),(4772,770),(4806,777),(4860,783),(4878,785),(4924,792),(4980,802),(5042,811),(5126,822),(5222,835),(5312,851),(5424,865)]
theorem paidJ89K8 : PrimeHeightJob row job89 (job89.block.steps[8]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ89K8 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ89K8.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job89 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ89K8
def capsJ90K0 : List (ℕ×ℕ) := [(4200,682),(4254,692),(4334,702),(4412,715),(4494,728),(4606,742),(4640,749),(4656,754),(4686,756),(4720,763),(4754,769),(4800,775),(4846,782),(4904,790),(4960,799),(5026,808),(5112,819),(5184,830)]
theorem paidJ90K0 : PrimeHeightJob row job90 (job90.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K0
def capsJ90K1 : List (ℕ×ℕ) := [(3932,642),(3966,647),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4908,791),(5012,807),(5124,821)]
theorem paidJ90K1 : PrimeHeightJob row job90 (job90.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K1
end ClosedCusp.HighWheel.CommonWheel258At36

namespace ClosedCusp.HighWheel.CommonWheel258At36
open LegendreP2.Skeleton ActualS8Row258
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
end ClosedCusp.HighWheel.CommonWheel258At36

namespace ClosedCusp.HighWheel.CommonWheel258At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ90K2 : List (ℕ×ℕ) := [(3812,625),(3840,628),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4838,780)]
theorem paidJ90K2 : PrimeHeightJob row job90 (job90.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K2
def capsJ90K3 : List (ℕ×ℕ) := [(3752,616),(3804,624),(3894,635),(3972,649),(4052,663),(4156,676),(4208,685),(4230,687),(4254,692),(4330,701),(4396,713),(4452,724),(4512,733),(4620,743),(4712,759)]
theorem paidJ90K3 : PrimeHeightJob row job90 (job90.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K3
def capsJ90K4 : List (ℕ×ℕ) := [(3532,584),(3576,591),(3632,598),(3700,608),(3782,619),(3882,633),(3924,641),(3970,648),(3972,649),(4016,656),(4052,663),(4066,665),(4086,669),(4106,671),(4142,675),(4206,684),(4298,695),(4380,710),(4442,723),(4536,734),(4566,738)]
theorem paidJ90K4 : PrimeHeightJob row job90 (job90.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K4
def capsJ90K5 : List (ℕ×ℕ) := [(3526,583),(3572,590),(3632,598),(3700,608),(3782,619),(3882,633),(3916,639),(3966,647),(4010,655),(4044,662),(4082,668),(4126,674),(4176,681),(4246,690),(4313,699)]
theorem paidJ90K5 : PrimeHeightJob row job90 (job90.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ90K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ90K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job90 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ90K5
def capsJ91K0 : List (ℕ×ℕ) := [(3347,556),(3394,564),(3444,571),(3516,580),(3578,592),(3666,603),(3704,609),(3750,615),(3780,618),(3796,623),(3872,631),(3946,644),(4016,656),(4082,668),(4170,679),(4254,692),(4298,695)]
theorem paidJ91K0 : PrimeHeightJob row job91 (job91.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K0
def capsJ91K1 : List (ℕ×ℕ) := [(3260,542),(3324,551),(3376,562),(3444,571),(3526,583),(3618,595),(3630,597),(3668,604),(3716,612),(3786,620),(3878,632),(3966,647),(4044,662),(4070,666)]
theorem paidJ91K1 : PrimeHeightJob row job91 (job91.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K1 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K1.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K1
def capsJ91K2 : List (ℕ×ℕ) := [(3158,528),(3204,534),(3260,542),(3332,552),(3394,564),(3458,574),(3510,578),(3542,585),(3566,589),(3576,591),(3618,595),(3668,604),(3716,612),(3786,620),(3878,632),(3966,647)]
theorem paidJ91K2 : PrimeHeightJob row job91 (job91.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K2
def capsJ91K3 : List (ℕ×ℕ) := [(2994,500),(3054,508),(3116,518),(3158,528),(3210,535),(3276,544),(3290,548),(3320,550),(3342,555),(3354,559),(3372,561),(3394,564),(3416,567),(3422,568),(3446,572),(3496,576),(3504,577),(3546,586),(3586,593),(3648,600),(3710,610),(3788,621),(3862,630)]
theorem paidJ91K3 : PrimeHeightJob row job91 (job91.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K3 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K3.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K3
def capsJ91K4 : List (ℕ×ℕ) := [(2924,487),(2946,491),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3630,597)]
theorem paidJ91K4 : PrimeHeightJob row job91 (job91.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ91K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ91K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job91 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ91K4
def capsJ92K0 : List (ℕ×ℕ) := [(2828,476),(2880,482),(2940,490),(3000,501),(3066,510),(3131,520),(3152,526),(3170,530),(3186,533),(3212,536),(3216,537),(3240,540),(3276,544),(3324,551),(3354,559),(3394,564),(3444,571),(3512,579),(3566,589)]
theorem paidJ92K0 : PrimeHeightJob row job92 (job92.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K0
def capsJ92K1 : List (ℕ×ℕ) := [(2762,465),(2816,473),(2880,482),(2952,493),(3034,506),(3054,508),(3102,515),(3150,524),(3186,533),(3236,539),(3288,547),(3347,556),(3410,566),(3428,569)]
theorem paidJ92K1 : PrimeHeightJob row job92 (job92.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K1 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K1
def capsJ92K2 : List (ℕ×ℕ) := [(2687,455),(2740,462),(2808,472),(2882,483),(2982,496),(3014,504),(3048,507),(3110,517),(3152,526),(3212,536),(3276,544),(3332,552)]
theorem paidJ92K2 : PrimeHeightJob row job92 (job92.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K2 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K2.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K2
end ClosedCusp.HighWheel.CommonWheel258At48

namespace ClosedCusp.HighWheel.CommonWheel258At48
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(90,2),(90,3),(90,4),(90,5),(91,0),(91,1),(91,2),(91,3),(91,4),(92,0),(92,1),(92,2)]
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
  · have e : job91=b := Option.some.inj jb
    subst b
    change job91.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ91K3
  rcases hp with rfl | hp
  · have e : job91=b := Option.some.inj jb
    subst b
    change job91.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ91K4
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K0
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K1
  subst pair
  have e : job92=b := Option.some.inj jb
  subst b
  change job92.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ92K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel258At48

namespace ClosedCusp.HighWheel.CommonWheel258At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ92K3 : List (ℕ×ℕ) := [(2506,427),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3236,539)]
theorem paidJ92K3 : PrimeHeightJob row job92 (job92.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K3
def capsJ92K4 : List (ℕ×ℕ) := [(2450,413),(2480,419),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3066,510)]
theorem paidJ92K4 : PrimeHeightJob row job92 (job92.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ92K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ92K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job92 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ92K4
def capsJ93K0 : List (ℕ×ℕ) := [(2380,404),(2406,407),(2440,411),(2466,417),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(2960,494)]
theorem paidJ93K0 : PrimeHeightJob row job93 (job93.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K0
def capsJ93K1 : List (ℕ×ℕ) := [(2318,393),(2336,397),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2890,484)]
theorem paidJ93K1 : PrimeHeightJob row job93 (job93.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K1
def capsJ93K2 : List (ℕ×ℕ) := [(2252,384),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2804,472)]
theorem paidJ93K2 : PrimeHeightJob row job93 (job93.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K2
def capsJ93K3 : List (ℕ×ℕ) := [(2120,365),(2126,366),(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2436,410),(2483,420),(2528,429),(2586,437),(2640,447),(2694,456),(2726,461)]
theorem paidJ93K3 : PrimeHeightJob row job93 (job93.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K3
def capsJ93K4 : List (ℕ×ℕ) := [(2020,352),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2226,381),(2252,384),(2288,389),(2296,390),(2326,395),(2330,396),(2370,402),(2436,410),(2483,420),(2528,429),(2582,436)]
theorem paidJ93K4 : PrimeHeightJob row job93 (job93.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ93K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ93K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job93 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ93K4
def capsJ94K0 : List (ℕ×ℕ) := [(2010,350),(2020,352),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2436,410),(2450,413)]
theorem paidJ94K0 : PrimeHeightJob row job94 (job94.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K0
def capsJ94K1 : List (ℕ×ℕ) := [(1958,340),(1970,343),(1988,345),(2004,349),(2016,351),(2024,353),(2036,355),(2060,357),(2086,361),(2126,366),(2154,370),(2172,373),(2190,376),(2202,379),(2226,381),(2256,385),(2296,390),(2336,397),(2380,404),(2430,409)]
theorem paidJ94K1 : PrimeHeightJob row job94 (job94.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K1
def capsJ94K2 : List (ℕ×ℕ) := [(1902,333),(1936,336),(1966,342),(1994,347),(2010,350),(2020,352),(2034,354),(2050,356),(2060,357),(2086,361),(2100,362),(2126,366),(2144,369),(2154,370),(2186,375),(2198,378),(2220,380),(2226,381),(2252,384),(2296,390),(2336,397),(2360,400)]
theorem paidJ94K2 : PrimeHeightJob row job94 (job94.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K2
def capsJ94K3 : List (ℕ×ℕ) := [(1816,317),(1830,321),(1850,323),(1854,324),(1866,325),(1876,327),(1882,328),(1890,329),(1896,331),(1898,332),(1902,333),(1922,334),(1932,335),(1936,336),(1940,337),(1944,338),(1951,339),(1962,341),(1966,342),(1982,344),(1988,345),(1992,346),(2000,348),(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2060,357),(2064,358),(2072,359),(2083,361),(2086,361),(2100,362),(2120,365),(2126,366),(2148,369),(2160,371),(2172,373),(2194,377),(2198,378),(2226,381),(2238,382),(2256,385),(2284,388),(2296,390)]
theorem paidJ94K3 : PrimeHeightJob row job94 (job94.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ94K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ94K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job94 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ94K3
def capsJ95K3 : List (ℕ×ℕ) := [(1476,257),(1530,266),(1535,267),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1636,288),(1650,289),(1652,290),(1672,292),(1682,294),(1692,296),(1706,299),(1726,301),(1742,304),(1750,305),(1770,309),(1784,313),(1806,315),(1824,319)]
theorem paidJ95K3 : PrimeHeightJob row job95 (job95.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K3 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K3.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K3
end ClosedCusp.HighWheel.CommonWheel258At60

namespace ClosedCusp.HighWheel.CommonWheel258At60
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(92,3),(92,4),(93,0),(93,1),(93,2),(93,3),(93,4),(94,0),(94,1),(94,2),(94,3),(95,3)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job92=b := Option.some.inj jb
    subst b
    change job92.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ92K3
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
  rcases hp with rfl | hp
  · have e : job93=b := Option.some.inj jb
    subst b
    change job93.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ93K2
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
  subst pair
  have e : job95=b := Option.some.inj jb
  subst b
  change job95.block.steps[3]?=some s at st
  simpa only [st,Option.getD_some] using paidJ95K3
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel258At60

namespace ClosedCusp.HighWheel.CommonWheel258At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ95K4 : List (ℕ×ℕ) := [(1456,253),(1466,256),(1482,258),(1496,261),(1500,262),(1535,267),(1546,274),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1636,288),(1649,289),(1662,291),(1682,294),(1700,298),(1720,300)]
theorem paidJ95K4 : PrimeHeightJob row job95 (job95.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ95K4 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ95K4.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job95 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ95K4
def capsJ96K0 : List (ℕ×ℕ) := [(1430,249),(1466,256),(1500,262),(1535,267),(1546,274),(1562,276),(1568,278),(1572,279),(1580,280),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1636,288),(1650,289),(1672,292),(1682,294)]
theorem paidJ96K0 : PrimeHeightJob row job96 (job96.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K0
def capsJ96K3 : List (ℕ×ℕ) := [(1220,215),(1238,218),(1262,221),(1284,225),(1314,229),(1344,234),(1370,240),(1398,244),(1430,249),(1460,255),(1490,260),(1530,266),(1535,267)]
theorem paidJ96K3 : PrimeHeightJob row job96 (job96.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K3
def capsJ96K4 : List (ℕ×ℕ) := [(1190,209),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1412,247),(1448,252)]
theorem paidJ96K4 : PrimeHeightJob row job96 (job96.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K4
def capsJ96K5 : List (ℕ×ℕ) := [(1186,208),(1200,211),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1410,246)]
theorem paidJ96K5 : PrimeHeightJob row job96 (job96.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ96K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ96K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job96 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ96K5
def capsJ97K0 : List (ℕ×ℕ) := [(1152,204),(1164,205),(1186,208),(1200,211),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1398,244)]
theorem paidJ97K0 : PrimeHeightJob row job97 (job97.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K0
def capsJ97K1 : List (ℕ×ℕ) := [(1092,193),(1106,195),(1116,197),(1124,199),(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1284,225),(1314,229),(1346,235),(1370,240)]
theorem paidJ97K1 : PrimeHeightJob row job97 (job97.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K1
def capsJ97K2 : List (ℕ×ℕ) := [(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1302,227)]
theorem paidJ97K2 : PrimeHeightJob row job97 (job97.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K2
def capsJ97K3 : List (ℕ×ℕ) := [(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1194,210),(1219,215)]
theorem paidJ97K3 : PrimeHeightJob row job97 (job97.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K3
def capsJ97K4 : List (ℕ×ℕ) := [(980,175),(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1186,208)]
theorem paidJ97K4 : PrimeHeightJob row job97 (job97.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ97K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ97K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job97 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ97K4
def capsJ98K0 : List (ℕ×ℕ) := [(976,174),(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205)]
theorem paidJ98K0 : PrimeHeightJob row job98 (job98.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K0
def capsJ98K1 : List (ℕ×ℕ) := [(930,166),(942,169),(960,171),(980,175),(998,178),(1020,182),(1046,186),(1070,190),(1106,195),(1134,201),(1151,204)]
theorem paidJ98K1 : PrimeHeightJob row job98 (job98.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K1
end ClosedCusp.HighWheel.CommonWheel258At72

namespace ClosedCusp.HighWheel.CommonWheel258At72
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(95,4),(96,0),(96,3),(96,4),(96,5),(97,0),(97,1),(97,2),(97,3),(97,4),(98,0),(98,1)]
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
end ClosedCusp.HighWheel.CommonWheel258At72

namespace ClosedCusp.HighWheel.CommonWheel258At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ98K2 : List (ℕ×ℕ) := [(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1080,191),(1092,193)]
theorem paidJ98K2 : PrimeHeightJob row job98 (job98.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K2
def capsJ98K3 : List (ℕ×ℕ) := [(848,154),(852,155),(860,156),(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1026,184)]
theorem paidJ98K3 : PrimeHeightJob row job98 (job98.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K3
def capsJ98K4 : List (ℕ×ℕ) := [(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(930,166),(960,171),(994,177),(997,178)]
theorem paidJ98K4 : PrimeHeightJob row job98 (job98.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K4
def capsJ98K5 : List (ℕ×ℕ) := [(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(930,166),(960,171),(976,174)]
theorem paidJ98K5 : PrimeHeightJob row job98 (job98.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ98K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ98K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job98 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ98K5
def capsJ99K0 : List (ℕ×ℕ) := [(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(908,164),(936,168),(960,171)]
theorem paidJ99K0 : PrimeHeightJob row job99 (job99.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K0
def capsJ99K1 : List (ℕ×ℕ) := [(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(908,164),(923,166)]
theorem paidJ99K1 : PrimeHeightJob row job99 (job99.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K1
def capsJ99K2 : List (ℕ×ℕ) := [(714,131),(720,132),(726,133),(732,134),(738,135),(744,136),(750,137),(762,139),(770,141),(776,142),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(864,157)]
theorem paidJ99K2 : PrimeHeightJob row job99 (job99.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K2
def capsJ99K3 : List (ℕ×ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(792,144),(810,147),(818,150),(838,152),(842,153)]
theorem paidJ99K3 : PrimeHeightJob row job99 (job99.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K3
def capsJ99K4 : List (ℕ×ℕ) := [(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(816,149)]
theorem paidJ99K4 : PrimeHeightJob row job99 (job99.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ99K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ99K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job99 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ99K4
def capsJ100K0 : List (ℕ×ℕ) := [(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(796,145)]
theorem paidJ100K0 : PrimeHeightJob row job100 (job100.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K0
def capsJ100K1 : List (ℕ×ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141)]
theorem paidJ100K1 : PrimeHeightJob row job100 (job100.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K1
def capsJ100K2 : List (ℕ×ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(702,129),(720,132),(727,134)]
theorem paidJ100K2 : PrimeHeightJob row job100 (job100.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K2
end ClosedCusp.HighWheel.CommonWheel258At84

namespace ClosedCusp.HighWheel.CommonWheel258At84
open LegendreP2.Skeleton ActualS8Row258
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
end ClosedCusp.HighWheel.CommonWheel258At84

namespace ClosedCusp.HighWheel.CommonWheel258At96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ100K3 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130)]
theorem paidJ100K3 : PrimeHeightJob row job100 (job100.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K3
def capsJ100K4 : List (ℕ×ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128)]
theorem paidJ100K4 : PrimeHeightJob row job100 (job100.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ100K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ100K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job100 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ100K4
def capsJ101K0 : List (ℕ×ℕ) := [(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(660,122)]
theorem paidJ101K0 : PrimeHeightJob row job101 (job101.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K0
def capsJ101K1 : List (ℕ×ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(649,120)]
theorem paidJ101K1 : PrimeHeightJob row job101 (job101.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K1
def capsJ101K2 : List (ℕ×ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(612,114)]
theorem paidJ101K2 : PrimeHeightJob row job101 (job101.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K2
def capsJ101K3 : List (ℕ×ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(596,111)]
theorem paidJ101K3 : PrimeHeightJob row job101 (job101.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K3
def capsJ101K4 : List (ℕ×ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(579,109)]
theorem paidJ101K4 : PrimeHeightJob row job101 (job101.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K4
def capsJ101K5 : List (ℕ×ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(546,102)]
theorem paidJ101K5 : PrimeHeightJob row job101 (job101.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ101K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ101K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job101 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ101K5
def capsJ102K0 : List (ℕ×ℕ) := [(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(546,102)]
theorem paidJ102K0 : PrimeHeightJob row job102 (job102.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K0
def capsJ102K1 : List (ℕ×ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(516,97)]
theorem paidJ102K1 : PrimeHeightJob row job102 (job102.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K1
def capsJ102K2 : List (ℕ×ℕ) := [(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(503,94)]
theorem paidJ102K2 : PrimeHeightJob row job102 (job102.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K2
def capsJ102K3 : List (ℕ×ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(487,93)]
theorem paidJ102K3 : PrimeHeightJob row job102 (job102.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K3
end ClosedCusp.HighWheel.CommonWheel258At96

namespace ClosedCusp.HighWheel.CommonWheel258At96
open LegendreP2.Skeleton ActualS8Row258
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
end ClosedCusp.HighWheel.CommonWheel258At96

namespace ClosedCusp.HighWheel.CommonWheel258At108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ102K4 : List (ℕ×ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88)]
theorem paidJ102K4 : PrimeHeightJob row job102 (job102.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ102K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ102K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job102 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ102K4
def capsJ103K0 : List (ℕ×ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(454,88)]
theorem paidJ103K0 : PrimeHeightJob row job103 (job103.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K0
def capsJ103K1 : List (ℕ×ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(435,83)]
theorem paidJ103K1 : PrimeHeightJob row job103 (job103.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K1
def capsJ103K2 : List (ℕ×ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80)]
theorem paidJ103K2 : PrimeHeightJob row job103 (job103.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K2
def capsJ103K3 : List (ℕ×ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78)]
theorem paidJ103K3 : PrimeHeightJob row job103 (job103.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K3
def capsJ103K4 : List (ℕ×ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74)]
theorem paidJ103K4 : PrimeHeightJob row job103 (job103.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ103K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ103K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job103 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ103K4
def capsJ104K0 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72)]
theorem paidJ104K0 : PrimeHeightJob row job104 (job104.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K0
def capsJ104K1 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(366,70)]
theorem paidJ104K1 : PrimeHeightJob row job104 (job104.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K1
def capsJ104K2 : List (ℕ×ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(362,69)]
theorem paidJ104K2 : PrimeHeightJob row job104 (job104.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K2
def capsJ104K3 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66)]
theorem paidJ104K3 : PrimeHeightJob row job104 (job104.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K3
def capsJ104K4 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(329,64)]
theorem paidJ104K4 : PrimeHeightJob row job104 (job104.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ104K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ104K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job104 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ104K4
def capsJ105K0 : List (ℕ×ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(312,62)]
theorem paidJ105K0 : PrimeHeightJob row job105 (job105.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K0
end ClosedCusp.HighWheel.CommonWheel258At108

namespace ClosedCusp.HighWheel.CommonWheel258At108
open LegendreP2.Skeleton ActualS8Row258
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
end ClosedCusp.HighWheel.CommonWheel258At108

namespace ClosedCusp.HighWheel.CommonWheel258At120
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ105K1 : List (ℕ×ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(309,61)]
theorem paidJ105K1 : PrimeHeightJob row job105 (job105.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K1
def capsJ105K2 : List (ℕ×ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59)]
theorem paidJ105K2 : PrimeHeightJob row job105 (job105.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K2
def capsJ105K3 : List (ℕ×ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(294,58)]
theorem paidJ105K3 : PrimeHeightJob row job105 (job105.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K3
def capsJ105K4 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(274,56)]
theorem paidJ105K4 : PrimeHeightJob row job105 (job105.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K4
def capsJ105K5 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52)]
theorem paidJ105K5 : PrimeHeightJob row job105 (job105.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ105K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ105K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job105 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ105K5
def capsJ106K0 : List (ℕ×ℕ) := [(230,47),(242,49),(252,51),(258,52)]
theorem paidJ106K0 : PrimeHeightJob row job106 (job106.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K0
def capsJ106K1 : List (ℕ×ℕ) := [(218,46),(230,47),(242,49),(252,51)]
theorem paidJ106K1 : PrimeHeightJob row job106 (job106.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K1
def capsJ106K2 : List (ℕ×ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(245,50)]
theorem paidJ106K2 : PrimeHeightJob row job106 (job106.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K2
def capsJ106K3 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(231,48)]
theorem paidJ106K3 : PrimeHeightJob row job106 (job106.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K3
def capsJ106K4 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(218,46)]
theorem paidJ106K4 : PrimeHeightJob row job106 (job106.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ106K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ106K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job106 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ106K4
def capsJ107K0 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(210,43),(214,45)]
theorem paidJ107K0 : PrimeHeightJob row job107 (job107.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K0
def capsJ107K1 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(212,44)]
theorem paidJ107K1 : PrimeHeightJob row job107 (job107.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K1
end ClosedCusp.HighWheel.CommonWheel258At120

namespace ClosedCusp.HighWheel.CommonWheel258At120
open LegendreP2.Skeleton ActualS8Row258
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
end ClosedCusp.HighWheel.CommonWheel258At120

namespace ClosedCusp.HighWheel.CommonWheel258At132
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ107K2 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(206,43)]
theorem paidJ107K2 : PrimeHeightJob row job107 (job107.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K2
def capsJ107K3 : List (ℕ×ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41)]
theorem paidJ107K3 : PrimeHeightJob row job107 (job107.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K3
def capsJ107K4 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39)]
theorem paidJ107K4 : PrimeHeightJob row job107 (job107.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K4
def capsJ107K5 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(176,37),(179,38)]
theorem paidJ107K5 : PrimeHeightJob row job107 (job107.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ107K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ107K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job107 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ107K5
def capsJ108K0 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(179,38)]
theorem paidJ108K0 : PrimeHeightJob row job108 (job108.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K0
def capsJ108K1 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(175,37)]
theorem paidJ108K1 : PrimeHeightJob row job108 (job108.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K1
def capsJ108K2 : List (ℕ×ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(166,36)]
theorem paidJ108K2 : PrimeHeightJob row job108 (job108.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K2
def capsJ108K3 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(152,32),(155,33)]
theorem paidJ108K3 : PrimeHeightJob row job108 (job108.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K3
def capsJ108K4 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(146,31),(150,32)]
theorem paidJ108K4 : PrimeHeightJob row job108 (job108.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ108K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ108K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job108 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ108K4
def capsJ109K0 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(146,31),(147,32)]
theorem paidJ109K0 : PrimeHeightJob row job109 (job109.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K0
def capsJ109K1 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31)]
theorem paidJ109K1 : PrimeHeightJob row job109 (job109.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K1
def capsJ109K2 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28),(136,29),(138,30)]
theorem paidJ109K2 : PrimeHeightJob row job109 (job109.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K2
end ClosedCusp.HighWheel.CommonWheel258At132

namespace ClosedCusp.HighWheel.CommonWheel258At132
open LegendreP2.Skeleton ActualS8Row258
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
end ClosedCusp.HighWheel.CommonWheel258At132

namespace ClosedCusp.HighWheel.CommonWheel258At144
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ109K3 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27),(130,28)]
theorem paidJ109K3 : PrimeHeightJob row job109 (job109.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K3
def capsJ109K4 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(126,27),(127,28)]
theorem paidJ109K4 : PrimeHeightJob row job109 (job109.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K4
def capsJ109K5 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(123,27)]
theorem paidJ109K5 : PrimeHeightJob row job109 (job109.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ109K5 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ109K5.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job109 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ109K5
def capsJ110K0 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(122,27)]
theorem paidJ110K0 : PrimeHeightJob row job110 (job110.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ110K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ110K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job110 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ110K0
def capsJ110K1 : List (ℕ×ℕ) := [(100,23),(110,24),(117,26)]
theorem paidJ110K1 : PrimeHeightJob row job110 (job110.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ110K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ110K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job110 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ110K1
def capsJ110K2 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ110K2 : PrimeHeightJob row job110 (job110.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ110K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ110K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job110 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ110K2
def capsJ110K3 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ110K3 : PrimeHeightJob row job110 (job110.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ110K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ110K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job110 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ110K3
def capsJ110K4 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ110K4 : PrimeHeightJob row job110 (job110.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ110K4 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ110K4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job110 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ110K4
def capsJ111K0 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(110,24)]
theorem paidJ111K0 : PrimeHeightJob row job111 (job111.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ111K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ111K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job111 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ111K0
def capsJ111K1 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ111K1 : PrimeHeightJob row job111 (job111.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ111K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ111K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job111 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ111K1
def capsJ121K2 : List (ℕ×ℕ) := [(14,5)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab .leaf .leaf)
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ122K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K2 : PrimeHeightJob row job122 (job122.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K2
end ClosedCusp.HighWheel.CommonWheel258At144

namespace ClosedCusp.HighWheel.CommonWheel258At144
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(109,3),(109,4),(109,5),(110,0),(110,1),(110,2),(110,3),(110,4),(111,0),(111,1),(121,2),(122,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job110=b := Option.some.inj jb
    subst b
    change job110.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ110K0
  rcases hp with rfl | hp
  · have e : job110=b := Option.some.inj jb
    subst b
    change job110.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ110K1
  rcases hp with rfl | hp
  · have e : job110=b := Option.some.inj jb
    subst b
    change job110.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ110K2
  rcases hp with rfl | hp
  · have e : job110=b := Option.some.inj jb
    subst b
    change job110.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ110K3
  rcases hp with rfl | hp
  · have e : job110=b := Option.some.inj jb
    subst b
    change job110.block.steps[4]?=some s at st
    simpa only [st,Option.getD_some] using paidJ110K4
  rcases hp with rfl | hp
  · have e : job111=b := Option.some.inj jb
    subst b
    change job111.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ111K0
  rcases hp with rfl | hp
  · have e : job111=b := Option.some.inj jb
    subst b
    change job111.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ111K1
  rcases hp with rfl | hp
  · have e : job121=b := Option.some.inj jb
    subst b
    change job121.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ121K2
  subst pair
  have e : job122=b := Option.some.inj jb
  subst b
  change job122.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ122K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel258At144

namespace ClosedCusp.HighWheel.CommonWheel258At156
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row258
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ122K3 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K3 : PrimeHeightJob row job122 (job122.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K3 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K3
def capsJ122K4 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ122K4 : PrimeHeightJob row job122 (job122.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K4 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ122K4.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K4
def capsJ123K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ123K0 : PrimeHeightJob row job123 (job123.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K0
def capsJ123K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ123K1 : PrimeHeightJob row job123 (job123.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl .leaf
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K1
def capsJ123K2 : List (ℕ×ℕ) := [(10,4)]
theorem paidJ123K2 : PrimeHeightJob row job123 (job123.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 265 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K2
end ClosedCusp.HighWheel.CommonWheel258At156

namespace ClosedCusp.HighWheel.CommonWheel258At156
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(122,3),(122,4),(123,0),(123,1),(123,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K3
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
  subst pair
  have e : job123=b := Option.some.inj jb
  subst b
  change job123.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ123K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel258At156

namespace ClosedCusp.CommonWheel258All
open LegendreP2.Skeleton ActualS8Row258
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel258At0.indices, HighWheel.CommonWheel258At12.indices, HighWheel.CommonWheel258At24.indices, HighWheel.CommonWheel258At36.indices, HighWheel.CommonWheel258At48.indices, HighWheel.CommonWheel258At60.indices, HighWheel.CommonWheel258At72.indices, HighWheel.CommonWheel258At84.indices, HighWheel.CommonWheel258At96.indices, HighWheel.CommonWheel258At108.indices, HighWheel.CommonWheel258At120.indices, HighWheel.CommonWheel258At132.indices, HighWheel.CommonWheel258At144.indices, HighWheel.CommonWheel258At156.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At72.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At84.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At96.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At108.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At120.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At132.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel258At144.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel258At156.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel258All
