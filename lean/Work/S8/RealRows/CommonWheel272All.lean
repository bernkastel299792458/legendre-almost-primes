import RowWheel
import S8.RealRows.ActualS8Row272
import Caps67u4
import Caps73u4
import CapsGroup109
import CapsGroup113
import S8.RealRows.Remainder
import CapsGroup127
import CapsGroup97
import Caps67u1
import Caps73u1
namespace ClosedCusp.HighWheel.CommonWheel272At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ121K1 : List (ℕ×ℕ) := [(20124,2910),(20472,2958),(20844,3007),(21292,3062),(21344,3070),(21636,3108),(21780,3128),(21996,3159),(22332,3202),(22400,3209),(22612,3245),(22824,3270),(22896,3278),(22920,3283),(23064,3300),(23244,3322),(23608,3369),(24052,3426),(24240,3447),(24376,3467),(24460,3477),(24532,3487),(24652,3503),(24992,3549),(25288,3594),(25464,3616),(25580,3629),(25980,3687),(26060,3695),(26392,3738),(26824,3798),(27412,3869),(27696,3908)]
theorem paidJ121K1 : PrimeHeightJob row job121 (job121.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K1
def capsJ121K2 : List (ℕ×ℕ) := [(19280,2796),(19452,2820),(19628,2845),(19844,2871),(20076,2901),(20300,2936),(20552,2969),(20840,3006),(21184,3048),(21536,3099),(21676,3114),(21804,3131),(21924,3148),(22056,3166),(22208,3184),(22392,3207),(22524,3230),(22712,3254),(22900,3279),(23148,3308),(23424,3344),(23696,3377),(23964,3412),(24304,3457),(24696,3510),(25108,3566),(25232,3584)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ122K0 : List (ℕ×ℕ) := [(18296,2663),(18496,2686),(18700,2717),(18892,2745),(19160,2774),(19416,2814),(19664,2850),(19940,2888),(20244,2927),(20508,2964),(20568,2971),(20584,2974),(20656,2983),(20764,2993),(20888,3012),(20964,3021),(21032,3028),(21196,3050),(21376,3074),(21396,3078),(21536,3099),(21608,3107),(21740,3122),(21924,3148),(22164,3179),(22432,3214),(22684,3250),(22976,3290),(23280,3329),(23660,3375),(24060,3427),(24368,3466)]
theorem paidJ122K0 : PrimeHeightJob row job122 (job122.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K0
def capsJ122K1 : List (ℕ×ℕ) := [(16684,2450),(16808,2463),(16912,2480),(17040,2496),(17192,2513),(17368,2538),(17532,2562),(17716,2588),(17928,2615),(18164,2645),(18444,2680),(18752,2722),(18760,2724),(18840,2734),(18892,2745),(18944,2754),(18988,2761),(19060,2768),(19184,2778),(19280,2796),(19392,2810),(19416,2814),(19472,2826),(19568,2838),(19664,2850),(19800,2865),(19932,2886),(20076,2901),(20208,2923),(20356,2944),(20448,2957),(20544,2967),(20764,2993),(21004,3026),(21292,3062),(21560,3102),(21864,3139),(22208,3184),(22556,3237),(22900,3279),(23068,3301)]
theorem paidJ122K1 : PrimeHeightJob row job122 (job122.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K1
def capsJ122K2 : List (ℕ×ℕ) := [(15848,2336),(15888,2342),(16000,2356),(16140,2373),(16268,2394),(16432,2413),(16604,2437),(16788,2462),(16980,2490),(17232,2518),(17500,2556),(17768,2595),(17824,2602),(17904,2610),(18000,2622),(18108,2636),(18216,2652),(18336,2668),(18484,2685),(18632,2707),(18704,2718),(18808,2729),(18944,2754),(19160,2774),(19356,2806),(19540,2835),(19748,2862),(19956,2891),(20208,2923),(20484,2960),(20808,3000),(21068,3034)]
theorem paidJ122K2 : PrimeHeightJob row job122 (job122.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K2 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ122K2.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K2
def capsJ123K0 : List (ℕ×ℕ) := [(15292,2261),(15420,2276),(15564,2296),(15720,2316),(15876,2339),(16048,2363),(16228,2388),(16444,2416),(16672,2448),(16924,2482),(17188,2512),(17232,2518),(17276,2525),(17368,2538),(17464,2553),(17576,2565),(17700,2584),(17732,2590),(17824,2602),(17984,2620),(18160,2644),(18284,2662),(18504,2688),(18736,2720),(18944,2754),(19204,2783),(19428,2817),(19700,2855),(19956,2891)]
theorem paidJ123K0 : PrimeHeightJob row job123 (job123.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ123K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K0
def capsJ123K1 : List (ℕ×ℕ) := [(14020,2085),(14152,2102),(14308,2122),(14440,2143),(14580,2165),(14736,2185),(14908,2210),(15068,2235),(15272,2258),(15524,2290),(15680,2310),(15756,2321),(15780,2325),(15828,2333),(15896,2344),(15984,2354),(16060,2366),(16176,2378),(16300,2395),(16396,2408),(16440,2414),(16592,2434),(16764,2457),(16772,2459),(16920,2481),(17080,2502),(17124,2506),(17304,2529),(17532,2562),(17740,2593),(18028,2626),(18364,2670),(18724,2719),(19128,2773),(19224,2787)]
theorem paidJ123K1 : PrimeHeightJob row job123 (job123.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ123K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K1
def capsJ123K2 : List (ℕ×ℕ) := [(13072,1954),(13172,1969),(13288,1982),(13400,2001),(13536,2017),(13684,2038),(13860,2061),(14032,2088),(14236,2114),(14440,2143),(14584,2166),(14604,2169),(14656,2173),(14672,2174),(14688,2178),(14736,2185),(14788,2192),(14848,2199),(14896,2209),(14908,2210),(14940,2216),(15000,2223),(15040,2229),(15096,2237),(15192,2246),(15280,2260),(15396,2273),(15520,2289),(15524,2290),(15632,2306),(15672,2308),(15824,2332),(15984,2354),(16176,2378),(16388,2406),(16608,2438),(16860,2470),(17128,2507),(17436,2547),(17576,2565)]
theorem paidJ123K2 : PrimeHeightJob row job123 (job123.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ123K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K2
def capsJ124K0 : List (ℕ×ℕ) := [(12816,1919),(12924,1933),(13028,1949),(13144,1964),(13288,1982),(13424,2004),(13584,2023),(13748,2049),(13948,2073),(14172,2104),(14340,2128),(14396,2136),(14404,2137),(14440,2143),(14484,2151),(14524,2157),(14568,2163),(14604,2169),(14672,2174),(14736,2185),(14804,2195),(14872,2205),(14924,2213),(15000,2223),(15064,2234),(15168,2244),(15272,2258),(15400,2274),(15556,2294),(15720,2316),(15880,2340),(16052,2364),(16252,2391),(16356,2403)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
def capsJ124K1 : List (ℕ×ℕ) := [(11720,1770),(11768,1780),(11824,1786),(11928,1796),(12052,1812),(12196,1831),(12324,1850),(12472,1872),(12620,1894),(12804,1916),(13004,1945),(13092,1958),(13144,1964),(13176,1971),(13200,1975),(13240,1980),(13312,1986),(13368,1997),(13440,2005),(13516,2016),(13604,2027),(13684,2038),(13692,2041),(13776,2052),(13892,2066),(13988,2080),(14016,2084),(14152,2102),(14288,2119),(14312,2123),(14440,2143),(14584,2166),(14748,2187),(14916,2211),(15096,2237),(15316,2263),(15576,2297),(15848,2336),(16036,2360)]
theorem paidJ124K1 : PrimeHeightJob row job124 (job124.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ124K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K1
def capsJ124K2 : List (ℕ×ℕ) := [(10756,1634),(10836,1645),(10912,1658),(11008,1670),(11088,1682),(11172,1694),(11288,1710),(11416,1727),(11556,1746),(11708,1768),(11908,1792),(12020,1808),(12064,1814),(12104,1821),(12184,1828),(12264,1841),(12324,1850),(12396,1862),(12480,1873),(12544,1884),(12620,1894),(12740,1907),(12816,1919),(12852,1924),(12964,1942),(13064,1953),(13092,1958),(13232,1978),(13384,2000),(13584,2023),(13788,2053),(14016,2084),(14260,2118),(14508,2154),(14644,2172)]
theorem paidJ124K2 : PrimeHeightJob row job124 (job124.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ124K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K2
def capsJ125K0 : List (ℕ×ℕ) := [(10740,1632),(10828,1644),(10884,1652),(10980,1666),(11076,1680),(11160,1693),(11260,1706),(11380,1723),(11524,1742),(11688,1764),(11848,1788),(11980,1804),(12048,1810),(12104,1821),(12184,1828),(12264,1841),(12336,1853),(12364,1859),(12448,1868),(12516,1880),(12608,1891),(12700,1905),(12816,1919),(12948,1937),(13088,1957),(13232,1978),(13384,2000),(13400,2001)]
theorem paidJ125K0 : PrimeHeightJob row job125 (job125.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K0 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K0.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K0
end ClosedCusp.HighWheel.CommonWheel272At0

namespace ClosedCusp.HighWheel.CommonWheel272At0
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(121,1),(121,2),(122,0),(122,1),(122,2),(123,0),(123,1),(123,2),(124,0),(124,1),(124,2),(125,0)]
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
  · have e : job122=b := Option.some.inj jb
    subst b
    change job122.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ122K2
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
  subst pair
  have e : job125=b := Option.some.inj jb
  subst b
  change job125.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ125K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At0

namespace ClosedCusp.HighWheel.CommonWheel272At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ125K1 : List (ℕ×ℕ) := [(9848,1505),(9944,1517),(10016,1533),(10092,1543),(10176,1554),(10296,1568),(10424,1586),(10576,1606),(10732,1631),(10884,1652),(10964,1663),(11000,1669),(11052,1674),(11060,1676),(11084,1681),(11120,1688),(11160,1693),(11204,1699),(11244,1704),(11260,1706),(11308,1714),(11376,1722),(11440,1732),(11452,1733),(11524,1742),(11608,1755),(11688,1764),(11768,1780),(11900,1791),(11944,1801),(12048,1810),(12208,1833),(12364,1859),(12516,1880),(12708,1906),(12940,1935),(13172,1969),(13380,1998)]
theorem paidJ125K1 : PrimeHeightJob row job125 (job125.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K1 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K1.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K1
def capsJ125K2 : List (ℕ×ℕ) := [(8976,1387),(9000,1392),(9036,1396),(9084,1402),(9124,1407),(9196,1416),(9264,1427),(9332,1437),(9420,1448),(9524,1462),(9644,1478),(9780,1496),(9944,1517),(10000,1530),(10012,1532),(10020,1534),(10052,1535),(10080,1540),(10092,1543),(10100,1544),(10112,1547),(10132,1549),(10152,1551),(10176,1554),(10220,1559),(10276,1566),(10348,1574),(10420,1585),(10472,1594),(10480,1596),(10576,1606),(10672,1619),(10696,1624),(10764,1635),(10848,1649),(10928,1659),(10960,1662),(11072,1679),(11188,1696),(11308,1714),(11452,1733),(11608,1755),(11764,1779),(11952,1802),(12196,1831),(12228,1836)]
theorem paidJ125K2 : PrimeHeightJob row job125 (job125.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K2 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K2.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K2
def capsJ125K3 : List (ℕ×ℕ) := [(8232,1280),(8272,1287),(8332,1294),(8400,1302),(8488,1314),(8600,1328),(8712,1345),(8828,1363),(8948,1381),(9064,1399),(9140,1410),(9156,1412),(9160,1413),(9168,1415),(9196,1416),(9212,1418),(9224,1420),(9256,1425),(9288,1430),(9320,1434),(9340,1439),(9364,1441),(9368,1442),(9412,1447),(9456,1454),(9508,1460),(9548,1465),(9568,1468),(9644,1478),(9736,1489),(9756,1492),(9828,1504),(9948,1518),(9972,1525),(9988,1529),(10056,1536),(10168,1553),(10296,1568),(10444,1590),(10624,1613),(10804,1641),(11000,1669),(11160,1693)]
theorem paidJ125K3 : PrimeHeightJob row job125 (job125.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K3 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K3.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K3
def capsJ125K4 : List (ℕ×ℕ) := [(7580,1183),(7672,1198),(7776,1211),(7896,1229),(7972,1241),(7996,1245),(8040,1251),(8104,1262),(8120,1264),(8184,1272),(8248,1283),(8260,1285),(8344,1297),(8400,1302),(8452,1310),(8472,1311),(8536,1322),(8564,1326),(8620,1332),(8664,1337),(8712,1345),(8804,1359),(8856,1367),(8896,1372),(8904,1374),(8932,1379),(8964,1384),(8984,1389),(8988,1390),(8992,1391),(9004,1394),(9036,1396),(9076,1401),(9124,1407),(9140,1410),(9160,1413),(9196,1416),(9224,1420),(9288,1430),(9320,1434),(9352,1440),(9432,1450),(9452,1453),(9524,1462),(9632,1475),(9640,1477),(9648,1479),(9768,1494),(9932,1515),(10080,1540),(10192,1557)]
theorem paidJ125K4 : PrimeHeightJob row job125 (job125.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K4 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K4.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K4
def capsJ125K5 : List (ℕ×ℕ) := [(7320,1151),(7392,1161),(7500,1173),(7620,1189),(7728,1207),(7832,1219),(7872,1226),(7908,1231),(7940,1235),(8040,1251),(8132,1266),(8144,1268),(8192,1274),(8256,1284),(8332,1294),(8372,1298),(8412,1306),(8512,1318),(8600,1328),(8628,1334),(8672,1339),(8744,1350),(8820,1360),(8824,1362),(8904,1374),(8976,1387),(9060,1397),(9144,1411),(9248,1424),(9308,1433)]
theorem paidJ125K5 : PrimeHeightJob row job125 (job125.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K5 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K5.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K5
def capsJ126K0 : List (ℕ×ℕ) := [(6888,1087),(6936,1093),(6980,1100),(7024,1107),(7076,1114),(7116,1122),(7168,1129),(7204,1135),(7264,1143),(7320,1151),(7392,1161),(7500,1173),(7620,1189),(7660,1196),(7692,1200),(7716,1205),(7760,1209),(7800,1215),(7840,1221),(7888,1228),(7908,1231),(7940,1235),(7992,1244),(8040,1251),(8052,1254),(8080,1259),(8132,1266),(8192,1274),(8248,1283),(8324,1292),(8404,1304),(8496,1316),(8608,1329),(8724,1347),(8856,1367),(8976,1387),(9004,1394)]
theorem paidJ126K0 : PrimeHeightJob row job126 (job126.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ126K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K0
def capsJ126K1 : List (ℕ×ℕ) := [(6380,1011),(6480,1026),(6540,1034),(6556,1037),(6636,1050),(6668,1055),(6696,1060),(6744,1065),(6772,1069),(6792,1073),(6864,1082),(6876,1084),(6936,1093),(6984,1101),(6988,1102),(6996,1103),(7056,1111),(7080,1115),(7112,1121),(7180,1130),(7236,1139),(7256,1141),(7284,1146),(7300,1148),(7332,1154),(7348,1157),(7392,1161),(7404,1163),(7416,1165),(7428,1166),(7468,1169),(7480,1170),(7512,1176),(7528,1179),(7576,1182),(7620,1189),(7648,1193),(7668,1197),(7692,1200),(7704,1202),(7728,1207),(7760,1209),(7844,1222),(7864,1225),(7880,1227),(7940,1235),(7980,1242),(8020,1247),(8040,1251),(8064,1255),(8080,1259),(8132,1266),(8208,1277),(8236,1281),(8304,1290),(8344,1297),(8476,1312),(8520,1319)]
theorem paidJ126K1 : PrimeHeightJob row job126 (job126.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K1 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ126K1.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K1
def capsJ126K2 : List (ℕ×ℕ) := [(6040,963),(6096,970),(6172,982),(6272,996),(6352,1008),(6384,1012),(6420,1018),(6500,1029),(6576,1042),(6624,1048),(6652,1054),(6688,1058),(6744,1065),(6748,1066),(6796,1074),(6864,1082),(6872,1083),(6944,1095),(6980,1100),(7012,1106),(7028,1108),(7072,1113),(7088,1117),(7108,1120),(7144,1125),(7168,1129),(7188,1131),(7232,1138),(7260,1142),(7268,1145),(7320,1151),(7348,1157),(7360,1159),(7364,1160),(7416,1165),(7500,1173),(7596,1185),(7704,1202),(7768,1210)]
theorem paidJ126K2 : PrimeHeightJob row job126 (job126.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K2 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ126K2.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K2
def capsJ127K0 : List (ℕ×ℕ) := [(5824,930),(5908,942),(6004,956),(6096,970),(6104,973),(6148,980),(6192,985),(6216,988),(6284,999),(6300,1001),(6368,1010),(6432,1020),(6452,1023),(6484,1028),(6552,1036),(6556,1037),(6612,1047),(6640,1051),(6676,1056),(6748,1066),(6760,1068),(6792,1073),(6832,1078),(6876,1084),(6928,1092),(6980,1100),(7004,1104),(7028,1108),(7084,1116),(7144,1125),(7200,1133),(7264,1143),(7324,1153),(7380,1161)]
theorem paidJ127K0 : PrimeHeightJob row job127 (job127.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ127K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K0
def capsJ127K1 : List (ℕ×ℕ) := [(5280,853),(5296,857),(5332,860),(5364,865),(5388,871),(5416,875),(5448,880),(5492,885),(5548,892),(5616,901),(5720,912),(5820,929),(5860,936),(5888,940),(5920,944),(5940,945),(5964,949),(6008,957),(6044,964),(6048,965),(6060,967),(6100,972),(6140,978),(6160,981),(6192,985),(6256,993),(6300,1001),(6312,1003),(6384,1012),(6468,1024),(6556,1037),(6644,1052),(6748,1066),(6864,1082),(6980,1100),(7096,1118)]
theorem paidJ127K1 : PrimeHeightJob row job127 (job127.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ127K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K1
def capsJ127K2 : List (ℕ×ℕ) := [(4984,803),(5042,811),(5130,823),(5234,837),(5328,853),(5450,869),(5544,879),(5616,889),(5708,903),(5766,915),(5806,920),(5841,925),(5910,934),(6020,950),(6172,969),(6336,994),(6484,1019)]
theorem paidJ127K2 : PrimeHeightJob row job127 (job127.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ127K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K2
def capsJ128K0 : List (ℕ×ℕ) := [(4890,786),(4958,798),(5040,810),(5130,823),(5238,838),(5348,855),(5370,860),(5402,863),(5466,871),(5544,879),(5646,894),(5738,910),(5856,925),(5976,944),(6092,960)]
theorem paidJ128K0 : PrimeHeightJob row job128 (job128.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K0
end ClosedCusp.HighWheel.CommonWheel272At12

namespace ClosedCusp.HighWheel.CommonWheel272At12
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(125,1),(125,2),(125,3),(125,4),(125,5),(126,0),(126,1),(126,2),(127,0),(127,1),(127,2),(128,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job128=b := Option.some.inj jb
  subst b
  change job128.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ128K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At12

namespace ClosedCusp.HighWheel.CommonWheel272At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ128K1 : List (ℕ×ℕ) := [(4436,720),(4482,727),(4542,735),(4622,744),(4696,758),(4772,770),(4846,782),(4903,790),(4944,794),(4970,800),(5000,805),(5032,809),(5040,810),(5072,815),(5124,821),(5138,825),(5180,829),(5250,839),(5266,842),(5310,850),(5348,855),(5370,860),(5450,869),(5558,882),(5686,900),(5806,920),(5944,937)]
theorem paidJ128K1 : PrimeHeightJob row job128 (job128.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K1 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K1.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K1
def capsJ128K2 : List (ℕ×ℕ) := [(4104,670),(4164,678),(4238,688),(4326,700),(4386,712),(4458,725),(4504,731),(4536,734),(4580,740),(4632,747),(4686,756),(4720,763),(4734,765),(4762,770),(4806,777),(4842,781),(4866,784),(4925,793),(4984,803),(5032,809),(5102,818),(5190,832),(5268,843),(5364,857),(5402,863)]
theorem paidJ128K2 : PrimeHeightJob row job128 (job128.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K2 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ128K2.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K2
def capsJ129K0 : List (ℕ×ℕ) := [(4082,668),(4156,676),(4230,687),(4322,700),(4396,713),(4494,728),(4512,733),(4566,738),(4628,746),(4690,757),(4740,766),(4798,775),(4878,785),(4958,798)]
theorem paidJ129K0 : PrimeHeightJob row job129 (job129.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K0
def capsJ129K1 : List (ℕ×ℕ) := [(3752,616),(3820,626),(3894,635),(3972,649),(4052,663),(4106,671),(4156,676),(4208,685),(4254,692),(4326,700),(4380,710),(4386,712),(4436,720),(4470,726),(4504,731),(4604,742),(4686,756),(4762,770),(4866,784),(4956,797)]
theorem paidJ129K1 : PrimeHeightJob row job129 (job129.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K1 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K1
def capsJ129K2 : List (ℕ×ℕ) := [(3416,567),(3458,574),(3518,581),(3576,591),(3656,601),(3750,615),(3782,619),(3840,628),(3862,630),(3912,638),(3972,649),(4036,660),(4082,668),(4104,670),(4176,681),(4254,692),(4356,706),(4436,720),(4508,732)]
theorem paidJ129K2 : PrimeHeightJob row job129 (job129.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K2
def capsJ129K3 : List (ℕ×ℕ) := [(3372,561),(3416,567),(3458,574),(3518,581),(3578,592),(3660,602),(3716,612),(3736,613),(3766,617),(3812,625),(3882,633),(3960,645),(4026,658),(4086,669),(4116,673)]
theorem paidJ129K3 : PrimeHeightJob row job129 (job129.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K3
def capsJ130K0 : List (ℕ×ℕ) := [(3140,523),(3180,531),(3222,538),(3278,545),(3334,553),(3394,564),(3428,569),(3446,572),(3458,574),(3504,577),(3542,585),(3576,591),(3618,595),(3638,599),(3668,604),(3684,607),(3716,612),(3786,620),(3878,632),(3966,647),(4044,662),(4066,665)]
theorem paidJ130K0 : PrimeHeightJob row job130 (job130.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K0
def capsJ130K1 : List (ℕ×ℕ) := [(2880,482),(2940,490),(2994,500),(3066,510),(3136,522),(3150,524),(3162,529),(3180,531),(3204,534),(3222,538),(3246,541),(3278,545),(3324,551),(3348,558),(3354,559),(3394,564),(3410,566),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3766,617)]
theorem paidJ130K1 : PrimeHeightJob row job130 (job130.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K1 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K1.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K1
def capsJ130K2 : List (ℕ×ℕ) := [(2798,470),(2840,478),(2906,485),(2982,496),(3054,508),(3066,510),(3110,517),(3118,519),(3150,524),(3180,531),(3212,536),(3260,542),(3320,550),(3360,560),(3416,567),(3434,570)]
theorem paidJ130K2 : PrimeHeightJob row job130 (job130.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K2
def capsJ131K0 : List (ℕ×ℕ) := [(2636,446),(2686,454),(2740,462),(2802,471),(2880,482),(2892,484),(2946,491),(2982,496),(3000,501),(3027,506),(3066,510),(3131,520),(3182,532),(3246,541),(3332,552)]
theorem paidJ131K0 : PrimeHeightJob row job131 (job131.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K0
def capsJ131K1 : List (ℕ×ℕ) := [(2390,406),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3136,522)]
theorem paidJ131K1 : PrimeHeightJob row job131 (job131.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K1
def capsJ131K2 : List (ℕ×ℕ) := [(2288,389),(2312,392),(2330,396),(2360,400),(2386,405),(2430,409),(2466,417),(2490,423),(2506,427),(2532,430),(2562,434),(2594,439),(2630,445),(2670,451),(2712,458),(2762,465),(2820,474),(2867,480)]
theorem paidJ131K2 : PrimeHeightJob row job131 (job131.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K2
end ClosedCusp.HighWheel.CommonWheel272At24

namespace ClosedCusp.HighWheel.CommonWheel272At24
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(128,1),(128,2),(129,0),(129,1),(129,2),(129,3),(130,0),(130,1),(130,2),(131,0),(131,1),(131,2)]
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
  · have e : job129=b := Option.some.inj jb
    subst b
    change job129.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ129K1
  rcases hp with rfl | hp
  · have e : job129=b := Option.some.inj jb
    subst b
    change job129.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ129K2
  rcases hp with rfl | hp
  · have e : job129=b := Option.some.inj jb
    subst b
    change job129.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ129K3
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
  subst pair
  have e : job131=b := Option.some.inj jb
  subst b
  change job131.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ131K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At24

namespace ClosedCusp.HighWheel.CommonWheel272At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ132K0 : List (ℕ×ℕ) := [(2202,379),(2252,384),(2318,393),(2380,404),(2436,410),(2456,415),(2480,419),(2490,423),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(2000,348),(2010,350),(2020,352),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2194,377),(2202,379),(2226,381),(2256,385),(2296,390),(2336,397),(2370,402),(2380,404),(2386,405),(2440,411),(2484,422),(2528,429),(2586,437),(2618,444)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
def capsJ132K2 : List (ℕ×ℕ) := [(1892,330),(1922,334),(1956,339),(1970,343),(1988,345),(1992,346),(2010,350),(2016,351),(2024,353),(2036,355),(2050,356),(2060,357),(2064,358),(2076,360),(2086,361),(2100,362),(2126,366),(2148,369),(2160,371),(2178,374),(2186,375),(2194,377),(2220,380),(2246,383),(2256,385),(2283,388),(2310,391),(2360,400),(2390,406)]
theorem paidJ132K2 : PrimeHeightJob row job132 (job132.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K2
def capsJ133K0 : List (ℕ×ℕ) := [(1850,323),(1882,328),(1890,329),(1919,334),(1944,338),(1947,339),(1958,340),(1966,342),(1984,345),(1994,347),(2004,349),(2010,350),(2016,351),(2024,353),(2034,354),(2036,355),(2050,356),(2064,358),(2076,360),(2079,361),(2102,363),(2126,366),(2132,367),(2148,369),(2154,370),(2172,373),(2183,375),(2190,376),(2194,377),(2220,380),(2238,382)]
theorem paidJ133K0 : PrimeHeightJob row job133 (job133.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K0
def capsJ134K1 : List (ℕ×ℕ) := [(1456,253),(1476,257),(1500,262),(1512,264),(1530,266),(1535,267),(1546,274),(1552,275),(1562,276),(1566,277),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1630,287),(1636,288),(1652,290),(1662,291),(1672,292),(1682,294),(1688,295),(1692,296),(1706,299),(1722,300),(1742,304),(1750,305),(1756,306),(1772,310),(1782,312),(1802,314),(1820,318)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ134K3 : List (ℕ×ℕ) := [(1284,225),(1304,228),(1322,231),(1344,234),(1362,237),(1376,241),(1398,244),(1422,248),(1448,252),(1476,257),(1500,262),(1526,265)]
theorem paidJ134K3 : PrimeHeightJob row job134 (job134.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K3
def capsJ135K0 : List (ℕ×ℕ) := [(1190,209),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1412,247),(1448,252),(1482,258),(1512,264)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
def capsJ135K1 : List (ℕ×ℕ) := [(1080,191),(1092,193),(1106,195),(1116,197),(1124,199),(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1284,225),(1314,229),(1346,235),(1370,240),(1387,243)]
theorem paidJ135K1 : PrimeHeightJob row job135 (job135.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K1
def capsJ135K2 : List (ℕ×ℕ) := [(1050,187),(1056,188),(1068,189),(1080,191),(1098,194),(1116,197),(1130,200),(1148,203),(1172,206),(1194,210),(1218,214),(1238,218),(1266,222)]
theorem paidJ135K2 : PrimeHeightJob row job135 (job135.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K2
def capsJ136K0 : List (ℕ×ℕ) := [(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1194,210),(1230,216),(1233,218)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ136K1 : List (ℕ×ℕ) := [(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1164,205)]
theorem paidJ136K1 : PrimeHeightJob row job136 (job136.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K1
def capsJ136K2 : List (ℕ×ℕ) := [(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1056,188)]
theorem paidJ136K2 : PrimeHeightJob row job136 (job136.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K2
end ClosedCusp.HighWheel.CommonWheel272At36

namespace ClosedCusp.HighWheel.CommonWheel272At36
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(132,0),(132,1),(132,2),(133,0),(134,1),(134,3),(135,0),(135,1),(135,2),(136,0),(136,1),(136,2)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K1
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K3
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
  subst pair
  have e : job136=b := Option.some.inj jb
  subst b
  change job136.block.steps[2]?=some s at st
  simpa only [st,Option.getD_some] using paidJ136K2
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At36

namespace ClosedCusp.HighWheel.CommonWheel272At48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ137K0 : List (ℕ×ℕ) := [(828,151),(838,152),(848,154),(852,155),(860,156),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1013,181)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ137K1 : List (ℕ×ℕ) := [(762,139),(770,141),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(908,164),(936,168),(966,172)]
theorem paidJ137K1 : PrimeHeightJob row job137 (job137.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K1
def capsJ137K2 : List (ℕ×ℕ) := [(714,131),(720,132),(726,133),(732,134),(738,135),(744,136),(750,137),(762,139),(770,141),(776,142),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(886,160)]
theorem paidJ137K2 : PrimeHeightJob row job137 (job137.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K2
def capsJ138K0 : List (ℕ×ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(792,144),(810,147),(818,150),(828,151)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
def capsJ138K1 : List (ℕ×ℕ) := [(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(805,146)]
theorem paidJ138K1 : PrimeHeightJob row job138 (job138.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K1
def capsJ138K2 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(738,135)]
theorem paidJ138K2 : PrimeHeightJob row job138 (job138.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K2
def capsJ139K0 : List (ℕ×ℕ) := [(586,109),(594,110),(600,112),(608,113),(612,114),(620,115),(634,117),(648,119),(660,122),(672,124),(680,126)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ139K1 : List (ℕ×ℕ) := [(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124)]
theorem paidJ139K1 : PrimeHeightJob row job139 (job139.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K1
def capsJ139K2 : List (ℕ×ℕ) := [(492,93),(504,94),(510,96),(518,98),(524,99),(534,100),(546,102),(560,105),(566,107),(576,108),(594,110),(612,114),(616,115)]
theorem paidJ139K2 : PrimeHeightJob row job139 (job139.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K2
def capsJ139K3 : List (ℕ×ℕ) := [(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(560,105)]
theorem paidJ139K3 : PrimeHeightJob row job139 (job139.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K3
def capsJ140K0 : List (ℕ×ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(560,105)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ140K1 : List (ℕ×ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(514,97)]
theorem paidJ140K1 : PrimeHeightJob row job140 (job140.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K1
end ClosedCusp.HighWheel.CommonWheel272At48

namespace ClosedCusp.HighWheel.CommonWheel272At48
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(137,0),(137,1),(137,2),(138,0),(138,1),(138,2),(139,0),(139,1),(139,2),(139,3),(140,0),(140,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job139=b := Option.some.inj jb
    subst b
    change job139.block.steps[3]?=some s at st
    simpa only [st,Option.getD_some] using paidJ139K3
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K0
  subst pair
  have e : job140=b := Option.some.inj jb
  subst b
  change job140.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ140K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At48

namespace ClosedCusp.HighWheel.CommonWheel272At60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ140K2 : List (ℕ×ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(470,89)]
theorem paidJ140K2 : PrimeHeightJob row job140 (job140.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K2
def capsJ141K0 : List (ℕ×ℕ) := [(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(427,82)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ141K2 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74)]
theorem paidJ141K2 : PrimeHeightJob row job141 (job141.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K2
def capsJ142K0 : List (ℕ×ℕ) := [(318,62),(324,63),(330,64),(336,65),(350,67),(362,69),(374,72)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ142K1 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(362,69)]
theorem paidJ142K1 : PrimeHeightJob row job142 (job142.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K1
def capsJ142K2 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(329,64)]
theorem paidJ142K2 : PrimeHeightJob row job142 (job142.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K2
def capsJ143K0 : List (ℕ×ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(307,61)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(297,59)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ143K2 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(260,52),(272,55)]
theorem paidJ143K2 : PrimeHeightJob row job143 (job143.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K2
def capsJ144K0 : List (ℕ×ℕ) := [(230,47),(242,49),(252,51)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ144K1 : List (ℕ×ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(252,51)]
theorem paidJ144K1 : PrimeHeightJob row job144 (job144.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K1
end ClosedCusp.HighWheel.CommonWheel272At60

namespace ClosedCusp.HighWheel.CommonWheel272At60
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(140,2),(141,0),(141,1),(141,2),(142,0),(142,1),(142,2),(143,0),(143,1),(143,2),(144,0),(144,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  subst pair
  have e : job144=b := Option.some.inj jb
  subst b
  change job144.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ144K1
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At60

namespace ClosedCusp.HighWheel.CommonWheel272At72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ144K2 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(227,47)]
theorem paidJ144K2 : PrimeHeightJob row job144 (job144.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K2
def capsJ144K3 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(207,43)]
theorem paidJ144K3 : PrimeHeightJob row job144 (job144.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K3
def capsJ145K0 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(206,43)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(190,41)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ145K2 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36),(173,37)]
theorem paidJ145K2 : PrimeHeightJob row job145 (job145.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K2
def capsJ146K0 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(170,37)]
theorem paidJ146K0 : PrimeHeightJob row job146 (job146.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K0
def capsJ146K1 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34)]
theorem paidJ146K1 : PrimeHeightJob row job146 (job146.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K1
def capsJ146K2 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30),(145,31)]
theorem paidJ146K2 : PrimeHeightJob row job146 (job146.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K2
def capsJ147K0 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28),(136,29),(139,30)]
theorem paidJ147K0 : PrimeHeightJob row job147 (job147.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K0
def capsJ147K1 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(132,29)]
theorem paidJ147K1 : PrimeHeightJob row job147 (job147.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K1
def capsJ147K2 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26)]
theorem paidJ147K2 : PrimeHeightJob row job147 (job147.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K2
def capsJ148K0 : List (ℕ×ℕ) := [(100,23),(110,24),(114,25)]
theorem paidJ148K0 : PrimeHeightJob row job148 (job148.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K0
end ClosedCusp.HighWheel.CommonWheel272At72

namespace ClosedCusp.HighWheel.CommonWheel272At72
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(144,2),(144,3),(145,0),(145,1),(145,2),(146,0),(146,1),(146,2),(147,0),(147,1),(147,2),(148,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  · have e : job146=b := Option.some.inj jb
    subst b
    change job146.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ146K0
  rcases hp with rfl | hp
  · have e : job146=b := Option.some.inj jb
    subst b
    change job146.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ146K1
  rcases hp with rfl | hp
  · have e : job146=b := Option.some.inj jb
    subst b
    change job146.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ146K2
  rcases hp with rfl | hp
  · have e : job147=b := Option.some.inj jb
    subst b
    change job147.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ147K0
  rcases hp with rfl | hp
  · have e : job147=b := Option.some.inj jb
    subst b
    change job147.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ147K1
  rcases hp with rfl | hp
  · have e : job147=b := Option.some.inj jb
    subst b
    change job147.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ147K2
  subst pair
  have e : job148=b := Option.some.inj jb
  subst b
  change job148.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ148K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At72

namespace ClosedCusp.HighWheel.CommonWheel272At84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row272
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ148K1 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ148K1 : PrimeHeightJob row job148 (job148.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K1
def capsJ148K2 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem paidJ148K2 : PrimeHeightJob row job148 (job148.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab .leaf .leaf)
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K2
def capsJ149K0 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem paidJ149K0 : PrimeHeightJob row job149 (job149.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ149K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ149K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job149 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ149K0
def capsJ159K1 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem paidJ159K1 : PrimeHeightJob row job159 (job159.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ159K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ159K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job159 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ159K1
def capsJ159K2 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ159K2 : PrimeHeightJob row job159 (job159.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ159K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ159K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job159 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ159K2
def capsJ160K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ160K0 : PrimeHeightJob row job160 (job160.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ160K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ160K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 279 rfl .leaf
    job160 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ160K0
end ClosedCusp.HighWheel.CommonWheel272At84

namespace ClosedCusp.HighWheel.CommonWheel272At84
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(148,1),(148,2),(149,0),(159,1),(159,2),(160,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job148=b := Option.some.inj jb
    subst b
    change job148.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ148K1
  rcases hp with rfl | hp
  · have e : job148=b := Option.some.inj jb
    subst b
    change job148.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ148K2
  rcases hp with rfl | hp
  · have e : job149=b := Option.some.inj jb
    subst b
    change job149.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ149K0
  rcases hp with rfl | hp
  · have e : job159=b := Option.some.inj jb
    subst b
    change job159.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ159K1
  rcases hp with rfl | hp
  · have e : job159=b := Option.some.inj jb
    subst b
    change job159.block.steps[2]?=some s at st
    simpa only [st,Option.getD_some] using paidJ159K2
  subst pair
  have e : job160=b := Option.some.inj jb
  subst b
  change job160.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ160K0
#print axioms indexed
end ClosedCusp.HighWheel.CommonWheel272At84

namespace ClosedCusp.CommonWheel272All
open LegendreP2.Skeleton ActualS8Row272
set_option maxHeartbeats 0
def indices := [HighWheel.CommonWheel272At0.indices, HighWheel.CommonWheel272At12.indices, HighWheel.CommonWheel272At24.indices, HighWheel.CommonWheel272At36.indices, HighWheel.CommonWheel272At48.indices, HighWheel.CommonWheel272At60.indices, HighWheel.CommonWheel272At72.indices, HighWheel.CommonWheel272At84.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel272At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel272At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel272At24.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel272At36.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel272At48.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel272At60.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.CommonWheel272At72.indexed i mem b s jb st
  subst g
  exact HighWheel.CommonWheel272At84.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.CommonWheel272All
