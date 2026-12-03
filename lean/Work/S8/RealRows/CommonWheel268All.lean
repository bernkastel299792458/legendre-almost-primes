import RowWheel
import S8.RealRows.ActualS8Row268
import Caps73u4
import CapsGroup113
import CapsGroup127
import CapsGroup97
import S8.RealRows.Remainder
import Caps67u1
import Caps67u4
import Caps73u1
import CapsGroup109
namespace ClosedCusp.HighWheel.CommonWheel268At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row268
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ117K1 : List (ℕ×ℕ) := [(20656,2983),(20812,3001),(21004,3026),(21196,3050),(21396,3078),(21408,3080),(21536,3099),(21660,3111),(21696,3116),(21864,3139),(21924,3148),(22056,3166),(22128,3175),(22208,3184),(22332,3202),(22432,3214),(22480,3222),(22516,3228),(22604,3243),(22676,3249),(22760,3262),(22840,3273),(22900,3279),(22988,3292),(23100,3304),(23168,3313),(23232,3319),(23280,3329),(23392,3340),(23520,3355),(23536,3357),(23580,3363),(23696,3377),(23832,3396),(23848,3400),(24048,3425),(24060,3427),(24120,3433),(24304,3457),(24448,3474),(24584,3493),(24772,3519),(24852,3529),(24988,3548),(25108,3566),(25356,3603),(25512,3624),(25772,3656),(25884,3672)]
theorem paidJ117K1 : PrimeHeightJob row job117 (job117.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K1
def capsJ117K2 : List (ℕ×ℕ) := [(20208,2923),(20272,2932),(20316,2940),(20376,2948),(20424,2955),(20500,2962),(20584,2974),(20700,2986),(20812,3001),(20948,3020),(21072,3035),(21260,3057),(21440,3083),(21660,3111),(21676,3114),(21740,3122),(21804,3131),(21864,3139),(21924,3148),(21992,3158),(22056,3166),(22064,3168),(22128,3175),(22208,3184),(22292,3196),(22404,3210),(22512,3227),(22592,3240),(22712,3254),(22824,3270),(22900,3279),(23016,3294),(23168,3313),(23280,3329),(23492,3351),(23644,3374)]
theorem paidJ117K2 : PrimeHeightJob row job117 (job117.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ117K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ117K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job117 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ117K2
def capsJ118K0 : List (ℕ×ℕ) := [(18920,2749),(19052,2766),(19224,2786),(19404,2811),(19564,2837),(19656,2850),(19740,2859),(19780,2864),(19884,2877),(20016,2893),(20104,2908),(20160,2915),(20228,2926),(20292,2935),(20316,2940),(20368,2946),(20416,2953),(20508,2964),(20568,2971),(20580,2972),(20612,2977),(20680,2985),(20796,2996),(20820,3002),(20844,3007),(20884,3011),(20964,3021),(21040,3030),(21064,3032),(21116,3040),(21228,3054),(21304,3065),(21344,3070),(21464,3087),(21564,3103),(21636,3108),(21780,3128),(21828,3134),(21916,3147),(21996,3159),(22084,3170),(22220,3186),(22400,3209),(22476,3221),(22592,3240),(22808,3267),(22960,3288),(23212,3317)]
theorem paidJ118K0 : PrimeHeightJob row job118 (job118.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K0
def capsJ118K1 : List (ℕ×ℕ) := [(17304,2529),(17364,2537),(17404,2543),(17460,2551),(17524,2560),(17600,2570),(17684,2581),(17736,2591),(17820,2601),(17916,2613),(18028,2626),(18160,2644),(18296,2663),(18452,2682),(18504,2688),(18540,2694),(18572,2699),(18604,2703),(18624,2705),(18636,2708),(18660,2713),(18688,2716),(18736,2720),(18800,2727),(18820,2731),(18856,2737),(18892,2745),(18924,2750),(18956,2755),(18984,2759),(19008,2763),(19056,2767),(19160,2774),(19200,2782),(19228,2788),(19308,2799),(19404,2811),(19424,2816),(19468,2825),(19528,2833),(19620,2843),(19644,2848),(19708,2856),(19824,2869),(19900,2881),(19932,2886),(20076,2901),(20172,2917),(20200,2921),(20204,2922),(20316,2940),(20448,2957),(20612,2977),(20808,3000),(21032,3028),(21292,3062),(21536,3099),(21640,3110)]
theorem paidJ118K1 : PrimeHeightJob row job118 (job118.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K1
def capsJ118K2 : List (ℕ×ℕ) := [(16732,2454),(16828,2466),(16912,2480),(17012,2493),(17128,2507),(17264,2524),(17316,2531),(17404,2543),(17500,2556),(17576,2565),(17600,2570),(17700,2584),(17732,2590),(17796,2598),(17896,2608),(17904,2610),(17916,2613),(17972,2619),(18044,2629),(18064,2630),(18132,2639),(18220,2653),(18316,2665),(18416,2675),(18444,2680),(18484,2685),(18528,2692),(18568,2698),(18572,2699),(18632,2707),(18688,2716),(18760,2724),(18840,2734),(18892,2745),(18944,2754),(18960,2756),(18988,2761),(19060,2768),(19160,2774),(19184,2778),(19280,2796),(19392,2810),(19472,2826),(19568,2838),(19664,2850),(19800,2865),(19816,2868)]
theorem paidJ118K2 : PrimeHeightJob row job118 (job118.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ118K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K2
def capsJ119K0 : List (ℕ×ℕ) := [(15876,2339),(15940,2351),(16044,2361),(16092,2369),(16200,2382),(16308,2397),(16440,2414),(16516,2425),(16596,2435),(16668,2447),(16768,2458),(16868,2472),(16912,2480),(16968,2487),(16976,2489),(17012,2493),(17076,2501),(17080,2502),(17148,2510),(17240,2520),(17332,2534),(17412,2544),(17436,2547),(17560,2563),(17576,2565),(17588,2568),(17640,2573),(17648,2576),(17700,2584),(17740,2593),(17764,2594),(17768,2595),(17776,2597),(17836,2603),(17848,2605),(17912,2612),(18000,2622),(18096,2633),(18108,2636),(18216,2652),(18276,2660),(18336,2668),(18480,2684),(18484,2685),(18632,2707),(18808,2729),(18956,2755),(19120,2771)]
theorem paidJ119K0 : PrimeHeightJob row job119 (job119.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K0
def capsJ119K1 : List (ℕ×ℕ) := [(14564,2162),(14672,2174),(14784,2190),(14872,2205),(14988,2220),(15040,2229),(15092,2236),(15096,2237),(15168,2244),(15216,2251),(15264,2256),(15340,2268),(15456,2281),(15520,2289),(15576,2297),(15672,2308),(15720,2316),(15756,2321),(15824,2332),(15868,2338),(15896,2344),(15920,2346),(15984,2354),(16028,2358),(16084,2368),(16132,2372),(16148,2375),(16184,2380),(16200,2382),(16228,2388),(16300,2395),(16328,2400),(16360,2404),(16380,2405),(16408,2409),(16444,2416),(16528,2427),(16600,2436),(16620,2440),(16708,2453),(16772,2459),(16828,2466),(16860,2470),(16940,2483),(16952,2485),(17072,2500),(17188,2512),(17232,2518),(17384,2541),(17436,2547),(17532,2562),(17576,2565),(17736,2591),(17964,2617),(18160,2644)]
theorem paidJ119K1 : PrimeHeightJob row job119 (job119.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K1
def capsJ119K2 : List (ℕ×ℕ) := [(13864,2063),(13980,2079),(14100,2096),(14228,2113),(14328,2126),(14376,2133),(14424,2140),(14508,2154),(14520,2156),(14580,2165),(14676,2175),(14784,2190),(14848,2199),(14852,2201),(14896,2209),(14908,2210),(14980,2219),(14988,2220),(15008,2225),(15048,2230),(15120,2240),(15216,2251),(15272,2258),(15276,2259),(15328,2265),(15396,2273),(15456,2281),(15460,2283),(15508,2288),(15552,2293),(15588,2301),(15632,2306),(15724,2318),(15824,2332),(15876,2339),(15920,2346),(16040,2361),(16048,2363),(16176,2378),(16320,2399),(16444,2416),(16596,2435)]
theorem paidJ119K2 : PrimeHeightJob row job119 (job119.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ119K2 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ119K2.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job119 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ119K2
def capsJ120K0 : List (ℕ×ℕ) := [(13356,1994),(13440,2005),(13540,2018),(13640,2031),(13748,2049),(13808,2055),(13872,2064),(13956,2075),(14016,2084),(14032,2088),(14112,2098),(14180,2105),(14220,2111),(14248,2116),(14252,2117),(14312,2123),(14340,2128),(14376,2133),(14440,2143),(14460,2146),(14476,2150),(14536,2158),(14564,2162),(14580,2165),(14672,2174),(14700,2179),(14708,2182),(14724,2183),(14736,2185),(14748,2187),(14772,2188),(14796,2193),(14840,2198),(14848,2199),(14868,2204),(14896,2209),(14924,2213),(14928,2214),(14944,2217),(14988,2220),(15008,2225),(15040,2229),(15060,2232),(15096,2237),(15104,2238),(15120,2240),(15192,2246),(15216,2251),(15264,2256),(15336,2267),(15428,2278),(15520,2289),(15628,2305),(15756,2321)]
theorem paidJ120K0 : PrimeHeightJob row job120 (job120.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K0
def capsJ120K1 : List (ℕ×ℕ) := [(12252,1839),(12340,1854),(12392,1861),(12488,1875),(12604,1890),(12644,1897),(12740,1907),(12824,1921),(12860,1926),(12924,1933),(13012,1946),(13028,1949),(13080,1955),(13116,1961),(13172,1969),(13232,1978),(13324,1988),(13332,1990),(13404,2002),(13480,2010),(13484,2011),(13524,2017),(13584,2023),(13652,2033),(13684,2038),(13744,2048),(13816,2056),(13820,2057),(13908,2069),(13948,2073),(14000,2082),(14052,2090),(14128,2101),(14188,2107),(14224,2112),(14236,2114),(14324,2125),(14368,2132),(14432,2142),(14536,2158),(14672,2174),(14724,2183),(14796,2193),(14880,2206),(15012,2226),(15168,2244),(15216,2251)]
theorem paidJ120K1 : PrimeHeightJob row job120 (job120.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K1 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K1.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K1
def capsJ120K2 : List (ℕ×ℕ) := [(11424,1728),(11476,1737),(11552,1745),(11616,1756),(11700,1766),(11764,1779),(11792,1782),(11820,1784),(11844,1787),(11888,1790),(11944,1801),(12040,1809),(12064,1814),(12120,1824),(12200,1832),(12212,1834),(12228,1836),(12264,1841),(12324,1850),(12332,1852),(12356,1857),(12368,1860),(12432,1866),(12448,1868),(12488,1875),(12508,1879),(12560,1885),(12564,1886),(12600,1889),(12616,1893),(12660,1897),(12684,1902),(12696,1904),(12740,1907),(12804,1916),(12824,1921),(12856,1925),(12912,1932),(12920,1933),(12964,1942),(13020,1947),(13028,1949),(13096,1959),(13148,1965),(13172,1969),(13248,1981),(13292,1983),(13344,1991),(13440,2005),(13452,2007),(13560,2021),(13684,2038),(13824,2058),(13908,2069)]
theorem paidJ120K2 : PrimeHeightJob row job120 (job120.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ120K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K2
def capsJ121K0 : List (ℕ×ℕ) := [(11200,1698),(11256,1705),(11308,1714),(11376,1722),(11440,1732),(11524,1742),(11568,1748),(11604,1754),(11608,1755),(11648,1761),(11704,1767),(11740,1775),(11760,1777),(11772,1781),(11820,1784),(11912,1793),(11944,1801),(11996,1805),(12000,1806),(12056,1813),(12096,1820),(12108,1822),(12152,1827),(12188,1829),(12268,1842),(12340,1854),(12360,1858),(12392,1861),(12420,1865),(12456,1870),(12488,1875),(12500,1877),(12516,1880),(12560,1885),(12608,1891),(12660,1897),(12708,1906),(12760,1912),(12824,1921),(12908,1931),(12980,1943)]
theorem paidJ121K0 : PrimeHeightJob row job121 (job121.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K0
end ClosedCusp.HighWheel.CommonWheel268At0

namespace ClosedCusp.HighWheel.CommonWheel268At0
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(117,1),(117,2),(118,0),(118,1),(118,2),(119,0),(119,1),(119,2),(120,0),(120,1),(120,2),(121,0)]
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
    change job119.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K1
  rcases hp with rfl | hp
  · have e : job119=b := Option.some.inj jb
    subst b
    change job119.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ119K2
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
  subst pair
  have e : job121=b := Option.some.inj jb
  subst b
  change job121.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ121K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel268At0

namespace ClosedCusp.HighWheel.CommonWheel268At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row268
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ121K1 : List (ℕ×ℕ) := [(10296,1568),(10372,1579),(10444,1590),(10532,1601),(10628,1614),(10692,1623),(10724,1630),(10748,1633),(10820,1642),(10828,1644),(10888,1653),(10932,1660),(10936,1661),(10964,1663),(10968,1664),(11000,1669),(11052,1674),(11056,1675),(11088,1682),(11120,1688),(11132,1689),(11140,1692),(11172,1694),(11204,1699),(11256,1705),(11288,1710),(11300,1712),(11304,1713),(11308,1714),(11328,1715),(11356,1718),(11360,1719),(11376,1722),(11400,1725),(11424,1728),(11440,1732),(11452,1733),(11456,1734),(11476,1737),(11504,1739),(11508,1740),(11552,1745),(11580,1750),(11584,1752),(11600,1753),(11620,1757),(11676,1762),(11720,1770),(11728,1772),(11760,1777),(11812,1783),(11888,1790),(11896,1791),(11908,1792),(11920,1794),(11980,1804),(12040,1809),(12080,1817),(12200,1832),(12324,1850),(12448,1868),(12544,1884),(12684,1902),(12736,1907)]
theorem paidJ121K1 : PrimeHeightJob row job121 (job121.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K1
def capsJ121K2 : List (ℕ×ℕ) := [(9432,1450),(9484,1457),(9548,1465),(9588,1470),(9632,1475),(9640,1477),(9716,1486),(9732,1488),(9756,1492),(9792,1498),(9812,1501),(9820,1503),(9888,1509),(9920,1514),(9944,1517),(9960,1521),(9968,1524),(10008,1531),(10012,1532),(10052,1535),(10056,1536),(10080,1540),(10100,1544),(10104,1545),(10120,1548),(10152,1551),(10176,1554),(10216,1558),(10220,1559),(10228,1560),(10236,1562),(10248,1563),(10296,1568),(10308,1570),(10352,1575),(10356,1576),(10368,1578),(10376,1580),(10404,1583),(10408,1583),(10416,1584),(10420,1585),(10440,1589),(10456,1592),(10480,1596),(10504,1597),(10548,1602),(10568,1604),(10584,1607),(10596,1610),(10624,1613),(10672,1619),(10692,1623),(10716,1627),(10720,1629),(10732,1631),(10748,1633),(10756,1634),(10780,1639),(10820,1642),(10828,1644),(10836,1645),(10844,1648),(10860,1651),(10888,1653),(10900,1656),(10912,1658),(10928,1659),(10932,1660),(10964,1663),(10972,1665),(11000,1669),(11008,1670),(11044,1673),(11100,1684),(11116,1687),(11136,1690),(11200,1698),(11204,1699),(11268,1708),(11296,1711),(11356,1718),(11400,1725),(11428,1730),(11464,1736),(11524,1742),(11620,1757),(11676,1762)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ122K0 : List (ℕ×ℕ) := [(9408,1446),(9452,1453),(9508,1460),(9548,1465),(9568,1468),(9632,1475),(9700,1483),(9736,1489),(9792,1498),(9868,1507),(9900,1511),(9952,1519),(9984,1528),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10104,1545),(10120,1548),(10152,1551),(10176,1554),(10192,1557),(10228,1560),(10252,1564),(10304,1569),(10348,1574),(10356,1576),(10380,1581),(10420,1585),(10456,1592),(10504,1597),(10532,1601),(10572,1605),(10616,1612),(10664,1618),(10688,1623)]
theorem paidJ122K0 : PrimeHeightJob row job122 (job122.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K0
def capsJ122K1 : List (ℕ×ℕ) := [(8668,1338),(8744,1350),(8760,1353),(8824,1362),(8896,1372),(8904,1374),(8912,1376),(8948,1381),(8976,1387),(8992,1391),(9000,1392),(9032,1395),(9052,1397),(9072,1400),(9100,1405),(9124,1407),(9132,1409),(9156,1412),(9160,1413),(9196,1416),(9212,1418),(9240,1421),(9264,1427),(9280,1429),(9288,1430),(9320,1434),(9324,1435),(9328,1436),(9336,1438),(9352,1440),(9372,1443),(9408,1446),(9440,1452),(9456,1454),(9484,1457),(9508,1460),(9520,1461),(9528,1463),(9532,1464),(9552,1466),(9592,1471),(9616,1475),(9636,1476),(9684,1480),(9688,1481),(9700,1483),(9732,1488),(9768,1494),(9780,1496),(9784,1497),(9820,1503),(9848,1505),(9868,1507),(9880,1508),(9900,1511),(9944,1517),(9952,1519),(9964,1523),(10000,1530),(10064,1538),(10080,1540),(10108,1546),(10168,1553),(10176,1554),(10272,1565),(10276,1566),(10296,1568),(10328,1572),(10372,1579),(10380,1581),(10476,1595),(10480,1596),(10532,1601),(10612,1611),(10672,1619)]
theorem paidJ122K1 : PrimeHeightJob row job122 (job122.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K1 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K1.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K1
def capsJ123K1 : List (ℕ×ℕ) := [(5640,893),(5720,905),(5790,917),(5808,921),(5880,929),(5882,930),(5964,941),(5999,947),(6049,954),(6114,964),(6152,968),(6182,971),(6188,973),(6256,981),(6336,994),(6354,997),(6372,1000),(6432,1007),(6472,1014),(6480,1017),(6534,1025),(6622,1038),(6640,1040),(6692,1048),(6723,1052),(6792,1063),(6852,1073),(6929,1084)]
theorem paidJ123K1 : PrimeHeightJob row job123 (job123.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K1 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K1.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K1
def capsJ123K2 : List (ℕ×ℕ) := [(5328,853),(5366,859),(5424,865),(5492,874),(5592,885),(5686,900),(5737,910),(5790,917),(5862,926),(5900,933),(5944,937),(5948,938),(6026,952),(6114,964),(6230,978),(6282,987)]
theorem paidJ123K2 : PrimeHeightJob row job123 (job123.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ123K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K2
def capsJ124K0 : List (ℕ×ℕ) := [(5138,825),(5190,832),(5258,840),(5312,851),(5370,860),(5450,869),(5502,876),(5558,882),(5574,884),(5629,892),(5664,896),(5737,910),(5810,922),(5900,933),(5976,944)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
def capsJ124K1 : List (ℕ×ℕ) := [(4714,760),(4742,767),(4780,772),(4806,777),(4846,782),(4900,789),(4958,798),(4974,801),(4996,804),(5012,807),(5040,810),(5068,814),(5082,816),(5112,819),(5138,825),(5150,827),(5184,830),(5238,838),(5286,846),(5328,853),(5376,861),(5414,864),(5450,869),(5556,881),(5678,898),(5745,911)]
theorem paidJ124K1 : PrimeHeightJob row job124 (job124.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K1 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K1.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K1
def capsJ124K2 : List (ℕ×ℕ) := [(4427,717),(4470,726),(4508,732),(4512,733),(4548,736),(4566,738),(4580,740),(4620,743),(4628,746),(4643,750),(4652,753),(4667,755),(4690,757),(4712,759),(4714,760),(4734,765),(4740,766),(4746,768),(4772,770),(4776,771),(4780,772),(4790,773),(4800,775),(4802,776),(4806,777),(4822,779),(4838,780),(4842,781),(4878,785),(4890,786),(4896,788),(4900,789),(4908,791),(4924,792),(4944,794),(4950,796),(4956,797),(4980,802),(4984,803),(5010,806),(5012,807),(5026,808),(5032,809),(5040,810),(5042,811),(5072,815),(5082,816),(5112,819),(5130,823),(5184,830),(5250,839),(5266,842)]
theorem paidJ124K2 : PrimeHeightJob row job124 (job124.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K2 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ124K2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K2
def capsJ125K0 : List (ℕ×ℕ) := [(4326,700),(4366,708),(4400,714),(4436,720),(4470,726),(4504,731),(4552,737),(4570,739),(4606,742),(4622,744),(4632,747),(4640,749),(4646,752),(4670,755),(4712,759),(4734,765),(4754,769),(4780,772),(4802,776),(4838,780),(4890,786),(4924,792)]
theorem paidJ125K0 : PrimeHeightJob row job125 (job125.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K0
def capsJ125K1 : List (ℕ×ℕ) := [(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4326,700),(4382,711),(4436,720),(4500,730),(4580,740),(4652,753),(4734,765),(4822,779)]
theorem paidJ125K1 : PrimeHeightJob row job125 (job125.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K1
def capsJ125K2 : List (ℕ×ℕ) := [(3638,599),(3668,604),(3704,609),(3750,615),(3792,622),(3842,629),(3862,630),(3894,635),(3924,641),(3962,646),(3995,652),(4020,657),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4160,677),(4207,685),(4254,692),(4330,701),(4396,713),(4407,715)]
theorem paidJ125K2 : PrimeHeightJob row job125 (job125.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ125K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K2
end ClosedCusp.HighWheel.CommonWheel268At12

namespace ClosedCusp.HighWheel.CommonWheel268At12
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(121,1),(121,2),(122,0),(122,1),(123,1),(123,2),(124,0),(124,1),(124,2),(125,0),(125,1),(125,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
    change job123.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K1
  rcases hp with rfl | hp
  · have e : job123=b := Option.some.inj jb
    subst b
    change job123.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ123K2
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
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K0
  rcases hp with rfl | hp
  · have e : job125=b := Option.some.inj jb
    subst b
    change job125.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ125K1
  subst pair
  have e : job125=b := Option.some.inj jb
  subst b
  change job125.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ125K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel268At12

namespace ClosedCusp.HighWheel.CommonWheel268At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row268
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ126K0 : List (ℕ×ℕ) := [(3630,597),(3660,602),(3684,607),(3714,611),(3752,616),(3792,622),(3834,627),(3872,631),(3912,638),(3946,644),(3972,649),(3998,654),(4032,659),(4060,664)]
theorem paidJ126K0 : PrimeHeightJob row job126 (job126.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K0
def capsJ126K1 : List (ℕ×ℕ) := [(3332,552),(3348,558),(3372,561),(3400,565),(3428,569),(3458,574),(3512,579),(3516,580),(3532,584),(3552,587),(3572,590),(3612,594),(3618,595),(3648,600),(3680,606),(3716,612),(3750,615),(3780,618),(3812,625),(3840,628),(3912,638),(3972,649),(4036,660)]
theorem paidJ126K1 : PrimeHeightJob row job126 (job126.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K1
def capsJ126K2 : List (ℕ×ℕ) := [(3056,509),(3102,515),(3136,522),(3158,528),(3182,532),(3204,534),(3212,536),(3216,537),(3222,538),(3236,539),(3246,541),(3264,543),(3282,546),(3288,547),(3312,549),(3336,554),(3348,558),(3360,560),(3376,562),(3394,564),(3416,567),(3428,569),(3444,571),(3496,576),(3500,576),(3542,585),(3578,592),(3632,598),(3684,607),(3700,608)]
theorem paidJ126K2 : PrimeHeightJob row job126 (job126.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K2 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K2.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K2
def capsJ126K3 : List (ℕ×ℕ) := [(3024,505),(3084,512),(3108,516),(3110,517),(3150,524),(3170,530),(3180,531),(3182,532),(3204,534),(3222,538),(3246,541),(3260,542),(3278,545),(3290,548),(3320,550),(3337,555),(3348,558),(3360,560),(3376,562),(3390,563)]
theorem paidJ126K3 : PrimeHeightJob row job126 (job126.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K3 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ126K3.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K3
def capsJ127K0 : List (ℕ×ℕ) := [(2774,467),(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3344,556)]
theorem paidJ127K0 : PrimeHeightJob row job127 (job127.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K0
def capsJ127K1 : List (ℕ×ℕ) := [(2552,432),(2562,434),(2582,436),(2594,439),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3097,515)]
theorem paidJ127K1 : PrimeHeightJob row job127 (job127.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K1
def capsJ127K2 : List (ℕ×ℕ) := [(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2838,477)]
theorem paidJ127K2 : PrimeHeightJob row job127 (job127.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K2
def capsJ128K0 : List (ℕ×ℕ) := [(2342,398),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2752,465)]
theorem paidJ128K0 : PrimeHeightJob row job128 (job128.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K0
def capsJ128K1 : List (ℕ×ℕ) := [(2154,370),(2178,374),(2198,378),(2235,382),(2284,388),(2322,394),(2336,397),(2360,400),(2390,406),(2406,407),(2456,415),(2490,423),(2528,429),(2582,436),(2598,440)]
theorem paidJ128K1 : PrimeHeightJob row job128 (job128.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K1 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K1
def capsJ128K2 : List (ℕ×ℕ) := [(2050,356),(2064,358),(2086,361),(2100,362),(2126,366),(2148,369),(2160,371),(2172,373),(2194,377),(2198,378),(2226,381),(2246,383),(2256,385),(2296,390),(2312,392),(2326,395),(2370,402),(2380,404)]
theorem paidJ128K2 : PrimeHeightJob row job128 (job128.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K2
def capsJ131K0 : List (ℕ×ℕ) := [(1398,244),(1412,247),(1436,250),(1456,253),(1482,258),(1500,262),(1530,266),(1535,267),(1538,272)]
theorem paidJ131K0 : PrimeHeightJob row job131 (job131.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K0
def capsJ131K1 : List (ℕ×ℕ) := [(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1410,246),(1436,250),(1460,255),(1488,259),(1512,264),(1526,265)]
theorem paidJ131K1 : PrimeHeightJob row job131 (job131.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K1
end ClosedCusp.HighWheel.CommonWheel268At24

namespace ClosedCusp.HighWheel.CommonWheel268At24
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(126,0),(126,1),(126,2),(126,3),(127,0),(127,1),(127,2),(128,0),(128,1),(128,2),(131,0),(131,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job131=b := Option.some.inj jb
    subst b
    change job131.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ131K0
  subst pair
  have e : job131=b := Option.some.inj jb
  subst b
  change job131.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ131K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel268At24

namespace ClosedCusp.HighWheel.CommonWheel268At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row268
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ131K2 : List (ℕ×ℕ) := [(1180,207),(1194,210),(1212,213),(1230,216),(1248,219),(1268,223),(1286,226),(1314,229),(1344,234),(1370,240),(1398,244)]
theorem paidJ131K2 : PrimeHeightJob row job131 (job131.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K2
def capsJ131K3 : List (ℕ×ℕ) := [(1164,205),(1186,208),(1200,211),(1218,214),(1232,217),(1254,220),(1278,224),(1281,225)]
theorem paidJ131K3 : PrimeHeightJob row job131 (job131.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K3
def capsJ132K0 : List (ℕ×ℕ) := [(1070,190),(1080,191),(1092,193),(1106,195),(1122,198),(1134,201),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1268,223)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1172,206)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
def capsJ132K2 : List (ℕ×ℕ) := [(960,171),(968,173),(980,175),(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1076,191)]
theorem paidJ132K2 : PrimeHeightJob row job132 (job132.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K2
def capsJ133K0 : List (ℕ×ℕ) := [(902,163),(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1044,186)]
theorem paidJ133K0 : PrimeHeightJob row job133 (job133.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K0
def capsJ133K1 : List (ℕ×ℕ) := [(828,151),(838,152),(848,154),(860,156),(872,158),(886,160),(902,163),(930,166),(960,171),(982,176)]
theorem paidJ133K1 : PrimeHeightJob row job133 (job133.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K1
def capsJ133K2 : List (ℕ×ℕ) := [(792,144),(806,146),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(898,162)]
theorem paidJ133K2 : PrimeHeightJob row job133 (job133.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K2
def capsJ134K0 : List (ℕ×ℕ) := [(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(860,156)]
theorem paidJ134K0 : PrimeHeightJob row job134 (job134.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K0
def capsJ134K1 : List (ℕ×ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(792,144),(810,147),(818,150),(827,151)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ134K2 : List (ℕ×ℕ) := [(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(754,138)]
theorem paidJ134K2 : PrimeHeightJob row job134 (job134.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K2
def capsJ135K0 : List (ℕ×ℕ) := [(634,117),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
end ClosedCusp.HighWheel.CommonWheel268At36

namespace ClosedCusp.HighWheel.CommonWheel268At36
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(131,2),(131,3),(132,0),(132,1),(132,2),(133,0),(133,1),(133,2),(134,0),(134,1),(134,2),(135,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job135=b := Option.some.inj jb
  subst b
  change job135.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ135K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel268At36

namespace ClosedCusp.HighWheel.CommonWheel268At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row268
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ135K1 : List (ℕ×ℕ) := [(586,109),(594,110),(600,112),(608,113),(612,114),(620,115),(634,117),(648,119),(660,122),(672,124),(680,126),(692,128)]
theorem paidJ135K1 : PrimeHeightJob row job135 (job135.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K1
def capsJ135K2 : List (ℕ×ℕ) := [(546,102),(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(634,117)]
theorem paidJ135K2 : PrimeHeightJob row job135 (job135.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K2
def capsJ136K0 : List (ℕ×ℕ) := [(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(585,109)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ136K1 : List (ℕ×ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(564,106),(576,108),(579,109)]
theorem paidJ136K1 : PrimeHeightJob row job136 (job136.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K1
def capsJ136K2 : List (ℕ×ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100)]
theorem paidJ136K2 : PrimeHeightJob row job136 (job136.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K2
def capsJ136K3 : List (ℕ×ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(487,93)]
theorem paidJ136K3 : PrimeHeightJob row job136 (job136.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K3
def capsJ137K0 : List (ℕ×ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(482,92)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ137K1 : List (ℕ×ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(445,85)]
theorem paidJ137K1 : PrimeHeightJob row job137 (job137.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K1
def capsJ137K2 : List (ℕ×ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(408,78)]
theorem paidJ137K2 : PrimeHeightJob row job137 (job137.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K2
def capsJ138K0 : List (ℕ×ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
def capsJ138K1 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(372,71)]
theorem paidJ138K1 : PrimeHeightJob row job138 (job138.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K1
def capsJ138K2 : List (ℕ×ℕ) := [(304,60),(310,61),(318,62),(324,63),(336,65),(341,66)]
theorem paidJ138K2 : PrimeHeightJob row job138 (job138.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K2
end ClosedCusp.HighWheel.CommonWheel268At48

namespace ClosedCusp.HighWheel.CommonWheel268At48
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(135,1),(135,2),(136,0),(136,1),(136,2),(136,3),(137,0),(137,1),(137,2),(138,0),(138,1),(138,2)]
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
end ClosedCusp.HighWheel.CommonWheel268At48

namespace ClosedCusp.HighWheel.CommonWheel268At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row268
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ139K0 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(329,64)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ139K1 : List (ℕ×ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(312,62)]
theorem paidJ139K1 : PrimeHeightJob row job139 (job139.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K1
def capsJ139K2 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(285,57)]
theorem paidJ139K2 : PrimeHeightJob row job139 (job139.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K2
def capsJ140K0 : List (ℕ×ℕ) := [(246,50),(252,51),(260,52),(266,53),(269,54)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ140K1 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(260,52),(263,53)]
theorem paidJ140K1 : PrimeHeightJob row job140 (job140.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K1
def capsJ140K2 : List (ℕ×ℕ) := [(212,44),(216,45),(218,46),(230,47),(240,48)]
theorem paidJ140K2 : PrimeHeightJob row job140 (job140.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K2
def capsJ141K0 : List (ℕ×ℕ) := [(210,43),(216,45),(218,46),(222,47)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(222,47)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ141K2 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42)]
theorem paidJ141K2 : PrimeHeightJob row job141 (job141.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K2
def capsJ141K3 : List (ℕ×ℕ) := [(176,37),(182,38),(183,39)]
theorem paidJ141K3 : PrimeHeightJob row job141 (job141.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K3
def capsJ142K0 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(176,37),(183,39)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ142K1 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36)]
theorem paidJ142K1 : PrimeHeightJob row job142 (job142.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K1
end ClosedCusp.HighWheel.CommonWheel268At60

namespace ClosedCusp.HighWheel.CommonWheel268At60
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(139,0),(139,1),(139,2),(140,0),(140,1),(140,2),(141,0),(141,1),(141,2),(141,3),(142,0),(142,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K0
  subst pair
  have e : job142=b := Option.some.inj jb
  subst b
  change job142.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ142K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel268At60

namespace ClosedCusp.HighWheel.CommonWheel268At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row268
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ142K2 : List (ℕ×ℕ) := [(146,31),(152,32),(154,33)]
theorem paidJ142K2 : PrimeHeightJob row job142 (job142.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K2
def capsJ143K0 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(151,32)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30),(141,31)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ143K2 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28)]
theorem paidJ143K2 : PrimeHeightJob row job143 (job143.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K2
def capsJ144K0 : List (ℕ×ℕ) := [(114,25),(120,26),(124,27)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ144K1 : List (ℕ×ℕ) := [(110,24),(119,26)]
theorem paidJ144K1 : PrimeHeightJob row job144 (job144.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K1
def capsJ144K2 : List (ℕ×ℕ) := [(100,23),(110,24)]
theorem paidJ144K2 : PrimeHeightJob row job144 (job144.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K2
def capsJ145K0 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ156K1 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ156K1 : PrimeHeightJob row job156 (job156.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K1
def capsJ156K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ156K2 : PrimeHeightJob row job156 (job156.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl .leaf
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K2
def capsJ157K0 : List (ℕ×ℕ) := [(10,4)]
theorem paidJ157K0 : PrimeHeightJob row job157 (job157.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 272 rfl (.slab .leaf .leaf)
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K0
end ClosedCusp.HighWheel.CommonWheel268At72

namespace ClosedCusp.HighWheel.CommonWheel268At72
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(142,2),(143,0),(143,1),(143,2),(144,0),(144,1),(144,2),(145,0),(145,1),(156,1),(156,2),(157,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K2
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
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K1
  rcases hp with rfl | hp
  · have e : job156=b := Option.some.inj jb
    subst b
    change job156.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ156K1
  rcases hp with rfl | hp
  · have e : job156=b := Option.some.inj jb
    subst b
    change job156.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ156K2
  subst pair
  have e : job157=b := Option.some.inj jb
  subst b
  change job157.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ157K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel268At72

namespace ClosedCusp.CommonWheel268All
open LegendreP2.Skeleton ActualS8Row268
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel268At0.indices, HighWheel.CommonWheel268At12.indices, HighWheel.CommonWheel268At24.indices, HighWheel.CommonWheel268At36.indices, HighWheel.CommonWheel268At48.indices, HighWheel.CommonWheel268At60.indices, HighWheel.CommonWheel268At72.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel268At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel268At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel268At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel268At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel268At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel268At60.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel268At72.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel268All
