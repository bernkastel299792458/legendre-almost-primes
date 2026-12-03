import Caps67u1
import Caps67u10
import Caps67u4
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow29Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c732bounds : List (ℕ × ℕ) := [(18790,2793),(19050,2824),(19350,2864),(19680,2909),(20040,2956),(20420,3012),(20850,3070),(21360,3135),(21900,3212),(22470,3293),(23140,3378),(23880,3479),(24730,3591),(25200,3657),(25320,3676),(25460,3692),(25620,3712),(25680,3718),(25810,3736),(26020,3765),(26150,3783),(26280,3794),(26570,3833),(26860,3875),(27150,3917),(27470,3960),(27790,4006),(28170,4052),(28590,4109),(29030,4170),(29530,4234),(30110,4307),(30750,4392),(31470,4485),(32220,4588),(33020,4699),(33960,4815),(35000,4953),(35330,5003)]
def c732tree : CapTree := (.slab .leaf .leaf)
theorem c732 : PaidIndex 29 732 := by
  have sub : c732bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c732bounds.Sublist Caps67u10.bounds)
  exact c732tree.paid (domain := p67.wheel) (blocks := c732bounds) (fun c h => Caps67u10.sound c (sub h)) 29 732 (by decide +kernel)
def c734bounds : List (ℕ × ℕ) := [(17320,2589),(17550,2617),(17780,2652),(18020,2687),(18300,2723),(18630,2764),(18990,2815),(19400,2868),(19840,2931),(20310,2998),(20840,3068),(21470,3149),(22140,3243),(22890,3345),(23150,3380),(23280,3393),(23410,3412),(23580,3431),(23710,3455),(23730,3458),(23860,3475),(24020,3497),(24050,3502),(24230,3521),(24440,3550),(24670,3582),(24900,3614),(25140,3649),(25410,3685),(25700,3724),(26020,3765),(26430,3813),(26840,3873),(27260,3934),(27720,3994),(28260,4062),(28820,4141),(29450,4224),(30170,4316),(30980,4422),(31850,4541),(32410,4617)]
def c734tree : CapTree := (.slab .leaf .leaf)
theorem c734 : PaidIndex 29 734 := by
  have sub : c734bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c734bounds.Sublist Caps67u10.bounds)
  exact c734tree.paid (domain := p67.wheel) (blocks := c734bounds) (fun c h => Caps67u10.sound c (sub h)) 29 734 (by decide +kernel)
def c735bounds : List (ℕ × ℕ) := [(16590,2489),(16740,2510),(16930,2534),(17130,2563),(17370,2593),(17610,2629),(17880,2666),(18160,2707),(18510,2748),(18920,2802),(19350,2864),(19830,2929),(20340,3002),(20960,3078),(21600,3172),(22160,3246),(22200,3253),(22260,3257),(22330,3268),(22340,3270),(22380,3277),(22410,3284),(22450,3290),(22490,3296),(22520,3302),(22590,3306),(22690,3317),(22810,3331),(22900,3348),(23050,3363),(23070,3367),(23180,3384),(23340,3403),(23540,3426),(23720,3457),(23900,3483),(24130,3509),(24390,3541),(24660,3578),(24920,3620),(25200,3657),(25550,3700),(25920,3751),(26350,3806),(26820,3869),(27270,3935),(27780,4004),(28380,4079),(29010,4165),(29770,4260),(30570,4370),(31040,4430)]
def c735tree : CapTree := (.slab .leaf .leaf)
theorem c735 : PaidIndex 29 735 := by
  have sub : c735bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c735bounds.Sublist Caps67u10.bounds)
  exact c735tree.paid (domain := p67.wheel) (blocks := c735bounds) (fun c h => Caps67u10.sound c (sub h)) 29 735 (by decide +kernel)
def c736bounds : List (ℕ × ℕ) := [(15930,2397),(16100,2417),(16260,2442),(16410,2465),(16590,2489),(16810,2517),(17030,2550),(17300,2584),(17590,2625),(17890,2668),(18220,2715),(18630,2764),(19060,2827),(19570,2891),(20110,2970),(20750,3051),(21280,3121),(21340,3131),(21390,3140),(21450,3148),(21470,3149),(21510,3155),(21560,3165),(21600,3172),(21660,3177),(21710,3187),(21780,3195),(21870,3206),(21970,3219),(22050,3231),(22120,3241),(22160,3246),(22270,3261),(22380,3277),(22470,3293),(22590,3306),(22730,3324),(22890,3345),(23070,3367),(23290,3395),(23560,3428),(23810,3468),(24090,3503),(24400,3545),(24730,3591),(25060,3640),(25440,3689),(25890,3743),(26370,3809),(26880,3878),(27430,3956),(28030,4038),(28690,4124),(29420,4222),(29730,4256)]
def c736tree : CapTree := (.slab .leaf .leaf)
theorem c736 : PaidIndex 29 736 := by
  have sub : c736bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c736bounds.Sublist Caps67u10.bounds)
  exact c736tree.paid (domain := p67.wheel) (blocks := c736bounds) (fun c h => Caps67u10.sound c (sub h)) 29 736 (by decide +kernel)
def c737bounds : List (ℕ × ℕ) := [(15270,2306),(15370,2321),(15520,2338),(15690,2359),(15860,2386),(16060,2412),(16260,2442),(16450,2473),(16680,2502),(16940,2535),(17200,2575),(17530,2616),(17880,2666),(18250,2719),(18690,2776),(19190,2843),(19780,2919),(20370,3006),(20680,3046),(21110,3097),(21120,3098),(21210,3111),(21540,3162),(22010,3226),(22490,3296),(23070,3367),(23710,3455),(23850,3474),(24220,3519),(24440,3550),(24580,3570),(24620,3573),(25020,3632),(25440,3689),(25920,3751),(26480,3824),(27090,3905),(27720,3994),(28440,4088),(28470,4093)]
def c737tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c737 : PaidIndex 29 737 := by
  have sub : c737bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c737bounds.Sublist Caps67u10.bounds)
  exact c737tree.paid (domain := p67.wheel) (blocks := c737bounds) (fun c h => Caps67u10.sound c (sub h)) 29 737 (by decide +kernel)
def c738bounds : List (ℕ × ℕ) := [(15000,2223),(15520,2289),(16092,2369),(16756,2456),(17508,2557),(18372,2672),(19348,2804),(19936,2888),(20340,2943),(20392,2951),(20928,3019),(21496,3098),(22144,3182),(22832,3278),(23616,3380),(24512,3496),(25452,3629),(26484,3768),(27268,3870)]
def c738tree : CapTree := (.slab .leaf .leaf)
theorem c738 : PaidIndex 29 738 := by
  have sub : c738bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c738bounds.Sublist Caps67u4.bounds)
  exact c738tree.paid (domain := p67.wheel) (blocks := c738bounds) (fun c h => Caps67u4.sound c (sub h)) 29 738 (by decide +kernel)
def c739bounds : List (ℕ × ℕ) := [(14420,2139),(14872,2205),(15400,2274),(15984,2354),(16648,2444),(17428,2545),(18316,2665),(19128,2773),(19324,2800),(19508,2832),(19564,2837),(20068,2901),(20584,2976),(21192,3053),(21860,3143),(22560,3242),(23356,3346),(24264,3464),(25232,3599),(26116,3717)]
def c739tree : CapTree := (.slab .leaf .leaf)
theorem c739 : PaidIndex 29 739 := by
  have sub : c739bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c739bounds.Sublist Caps67u4.bounds)
  exact c739tree.paid (domain := p67.wheel) (blocks := c739bounds) (fun c h => Caps67u4.sound c (sub h)) 29 739 (by decide +kernel)
def c740bounds : List (ℕ × ℕ) := [(13860,2061),(14336,2127),(14848,2199),(15444,2279),(16104,2370),(16868,2472),(17720,2589),(18368,2671),(18708,2719),(18844,2735),(19356,2806),(19900,2882),(20496,2963),(21184,3052),(21924,3153),(22740,3264),(23668,3386),(24700,3524),(25012,3567)]
def c740tree : CapTree := (.slab .leaf .leaf)
theorem c740 : PaidIndex 29 740 := by
  have sub : c740bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c740bounds.Sublist Caps67u4.bounds)
  exact c740tree.paid (domain := p67.wheel) (blocks := c740bounds) (fun c h => Caps67u4.sound c (sub h)) 29 740 (by decide +kernel)
def c741bounds : List (ℕ × ℕ) := [(13240,1980),(13652,2033),(14100,2096),(14580,2165),(15116,2239),(15756,2321),(16472,2419),(17304,2529),(17532,2562),(17908,2611),(17940,2617),(18332,2667),(18816,2730),(19332,2802),(19884,2878),(20484,2962),(21180,3050),(21932,3155),(22756,3267),(23696,3389),(23956,3424)]
def c741tree : CapTree := (.slab .leaf .leaf)
theorem c741 : PaidIndex 29 741 := by
  have sub : c741bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps67u4.bounds)
  exact c741tree.paid (domain := p67.wheel) (blocks := c741bounds) (fun c h => Caps67u4.sound c (sub h)) 29 741 (by decide +kernel)
def c742bounds : List (ℕ × ℕ) := [(12708,1906),(13080,1955),(13492,2013),(13960,2076),(14468,2148),(15012,2226),(15680,2310),(16432,2413),(16788,2462),(17124,2506),(17204,2515),(17500,2556),(17912,2612),(18384,2674),(18884,2744),(19448,2819),(20076,2902),(20768,2997),(21512,3100),(22380,3211),(22944,3293)]
def c742tree : CapTree := (.slab .leaf .leaf)
theorem c742 : PaidIndex 29 742 := by
  have sub : c742bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps67u4.bounds)
  exact c742tree.paid (domain := p67.wheel) (blocks := c742bounds) (fun c h => Caps67u4.sound c (sub h)) 29 742 (by decide +kernel)
def c743bounds : List (ℕ × ℕ) := [(12480,1873),(12860,1926),(13308,1985),(13792,2054),(14340,2128),(14924,2213),(15608,2303),(16408,2409),(16456,2418),(16500,2422),(16808,2463),(17212,2516),(17652,2577),(18156,2642),(18704,2718),(19324,2800),(19956,2892),(20680,2987),(21488,3096),(21972,3160)]
def c743tree : CapTree := (.slab .leaf .leaf)
theorem c743 : PaidIndex 29 743 := by
  have sub : c743bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps67u4.bounds)
  exact c743tree.paid (domain := p67.wheel) (blocks := c743bounds) (fun c h => Caps67u4.sound c (sub h)) 29 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(12248,1838),(12612,1892),(13028,1949),(13492,2013),(14020,2085),(14584,2166),(15236,2253),(15984,2354),(16104,2370),(16156,2376),(16440,2414),(16812,2464),(17240,2520),(17700,2584),(18220,2653),(18820,2731),(19452,2820),(20160,2916),(20944,3022),(21504,3099)]
def c744tree : CapTree := (.slab .leaf .leaf)
theorem c744 : PaidIndex 29 744 := by
  have sub : c744bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps67u4.bounds)
  exact c744tree.paid (domain := p67.wheel) (blocks := c744bounds) (fun c h => Caps67u4.sound c (sub h)) 29 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(11720,1770),(12080,1817),(12472,1872),(12924,1933),(13408,2003),(13972,2078),(14584,2166),(15292,2261),(15456,2281),(15772,2324),(15824,2332),(16132,2372),(16524,2426),(16952,2485),(17444,2549),(18000,2622),(18632,2707),(19332,2802),(20092,2907),(20936,3021),(21044,3035)]
def c745tree : CapTree := (.slab .leaf .leaf)
theorem c745 : PaidIndex 29 745 := by
  have sub : c745bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps67u4.bounds)
  exact c745tree.paid (domain := p67.wheel) (blocks := c745bounds) (fun c h => Caps67u4.sound c (sub h)) 29 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(11232,1702),(11528,1743),(11860,1789),(12264,1841),(12696,1904),(13176,1971),(13716,2045),(14340,2128),(14784,2190),(15012,2226),(15172,2246),(15280,2260),(15588,2301),(15924,2347),(16312,2398),(16756,2456),(17260,2523),(17800,2599),(18444,2680),(19168,2777),(19920,2885),(20156,2916)]
def c746tree : CapTree := (.slab .leaf .leaf)
theorem c746 : PaidIndex 29 746 := by
  have sub : c746bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps67u4.bounds)
  exact c746tree.paid (domain := p67.wheel) (blocks := c746bounds) (fun c h => Caps67u4.sound c (sub h)) 29 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(10820,1642),(11116,1687),(11452,1733),(11820,1784),(12276,1843),(12772,1914),(13344,1991),(13992,2081),(14212,2110),(14472,2149),(14552,2161),(14772,2188),(15064,2234),(15428,2278),(15828,2333),(16268,2394),(16776,2460),(17364,2537),(18028,2626),(18800,2727),(19304,2800)]
def c747tree : CapTree := (.slab .leaf .leaf)
theorem c747 : PaidIndex 29 747 := by
  have sub : c747bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps67u4.bounds)
  exact c747tree.paid (domain := p67.wheel) (blocks := c747bounds) (fun c h => Caps67u4.sound c (sub h)) 29 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(10380,1581),(10692,1623),(11032,1671),(11400,1725),(11792,1782),(12276,1843),(12816,1919),(13424,2004),(13620,2029),(13876,2065),(13956,2075),(14172,2104),(14472,2149),(14804,2195),(15168,2244),(15584,2300),(16048,2363),(16592,2434),(17212,2516),(17904,2610),(18488,2686)]
def c748tree : CapTree := (.slab .leaf .leaf)
theorem c748 : PaidIndex 29 748 := by
  have sub : c748bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps67u4.bounds)
  exact c748tree.paid (domain := p67.wheel) (blocks := c748bounds) (fun c h => Caps67u4.sound c (sub h)) 29 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(9972,1525),(10276,1566),(10628,1614),(11000,1669),(11416,1727),(11912,1793),(12464,1871),(13080,1955),(13088,1957),(13352,1993),(13384,2000),(13656,2034),(13988,2080),(14364,2130),(14772,2188),(15208,2250),(15720,2316),(16300,2395),(16940,2483),(17684,2581),(17708,2586)]
def c749tree : CapTree := (.slab .leaf .leaf)
theorem c749 : PaidIndex 29 749 := by
  have sub : c749bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps67u4.bounds)
  exact c749tree.paid (domain := p67.wheel) (blocks := c749bounds) (fun c h => Caps67u4.sound c (sub h)) 29 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(9548,1465),(9812,1501),(10084,1542),(10420,1585),(10776,1638),(11172,1694),(11616,1756),(12124,1826),(12492,1876),(12700,1905),(12708,1906),(12836,1923),(12944,1936),(13192,1974),(13484,2011),(13816,2056),(14188,2107),(14568,2163),(14992,2221),(15484,2286),(16044,2361),(16660,2446),(16960,2486)]
def c750tree : CapTree := (.slab .leaf .leaf)
theorem c750 : PaidIndex 29 750 := by
  have sub : c750bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps67u4.bounds)
  exact c750tree.paid (domain := p67.wheel) (blocks := c750bounds) (fun c h => Caps67u4.sound c (sub h)) 29 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(9160,1413),(9412,1447),(9728,1487),(10056,1536),(10432,1588),(10844,1648),(11304,1713),(11824,1786),(12020,1808),(12268,1842),(12308,1850),(12516,1880),(12812,1918),(13132,1963),(13488,2012),(13896,2067),(14340,2128),(14836,2197),(15396,2273),(16032,2359),(16244,2390)]
def c751tree : CapTree := (.slab .leaf .leaf)
theorem c751 : PaidIndex 29 751 := by
  have sub : c751bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps67u4.bounds)
  exact c751tree.paid (domain := p67.wheel) (blocks := c751bounds) (fun c h => Caps67u4.sound c (sub h)) 29 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(8832,1364),(9084,1402),(9368,1442),(9728,1487),(10100,1544),(10568,1604),(11068,1678),(11528,1743),(11620,1757),(11740,1775),(11804,1783),(12020,1808),(12324,1850),(12660,1897),(13032,1950),(13452,2007),(13944,2072),(14468,2148),(15028,2228),(15556,2294)]
def c752tree : CapTree := (.slab .leaf .leaf)
theorem c752 : PaidIndex 29 752 := by
  have sub : c752bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps67u4.bounds)
  exact c752tree.paid (domain := p67.wheel) (blocks := c752bounds) (fun c h => Caps67u4.sound c (sub h)) 29 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(8472,1311),(8712,1345),(8960,1383),(9244,1423),(9568,1468),(9952,1519),(10376,1580),(10844,1648),(11040,1672),(11228,1701),(11320,1715),(11428,1730),(11640,1759),(11912,1793),(12224,1835),(12528,1883),(12904,1930),(13324,1988),(13788,2053),(14320,2124),(14880,2206),(14900,2210)]
def c753tree : CapTree := (.slab .leaf .leaf)
theorem c753 : PaidIndex 29 753 := by
  have sub : c753bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps67u4.bounds)
  exact c753tree.paid (domain := p67.wheel) (blocks := c753bounds) (fun c h => Caps67u4.sound c (sub h)) 29 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(8124,1265),(8344,1297),(8620,1332),(8912,1376),(9244,1423),(9636,1476),(10064,1538),(10584,1607),(10616,1612),(10828,1644),(10856,1651),(11064,1677),(11304,1713),(11580,1750),(11912,1793),(12292,1845),(12684,1902),(13144,1964),(13664,2035),(14248,2116),(14272,2119)]
def c754tree : CapTree := (.slab .leaf .leaf)
theorem c754 : PaidIndex 29 754 := by
  have sub : c754bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps67u4.bounds)
  exact c754tree.paid (domain := p67.wheel) (blocks := c754bounds) (fun c h => Caps67u4.sound c (sub h)) 29 754 (by decide +kernel)
def c755bounds : List (ℕ × ℕ) := [(7804,1217),(8020,1247),(8240,1282),(8500,1317),(8804,1359),(9124,1407),(9492,1458),(9944,1517),(10120,1548),(10304,1569),(10412,1584),(10508,1598),(10720,1629),(10960,1662),(11204,1699),(11476,1737),(11768,1780),(12120,1824),(12508,1879),(12956,1940),(13476,2009),(13668,2036)]
def c755tree : CapTree := (.slab .leaf .leaf)
theorem c755 : PaidIndex 29 755 := by
  have sub : c755bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps67u4.bounds)
  exact c755tree.paid (domain := p67.wheel) (blocks := c755bounds) (fun c h => Caps67u4.sound c (sub h)) 29 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(7492,1172),(7700,1201),(7940,1235),(8188,1273),(8480,1313),(8820,1360),(9168,1415),(9588,1470),(9736,1489),(9932,1515),(9984,1528),(10104,1545),(10328,1572),(10584,1607),(10840,1647),(11112,1686),(11424,1728),(11760,1777),(12192,1830),(12660,1897),(13092,1958)]
def c756tree : CapTree := (.slab .leaf .leaf)
theorem c756 : PaidIndex 29 756 := by
  have sub : c756bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps67u4.bounds)
  exact c756tree.paid (domain := p67.wheel) (blocks := c756bounds) (fun c h => Caps67u4.sound c (sub h)) 29 756 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 29 j } := [⟨732, c732⟩,⟨734, c734⟩,⟨735, c735⟩,⟨736, c736⟩,⟨737, c737⟩,⟨738, c738⟩,⟨739, c739⟩,⟨740, c740⟩,⟨741, c741⟩,⟨742, c742⟩,⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩,⟨755, c755⟩,⟨756, c756⟩]
def batch : PaidBatch 29 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow29Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow29Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c757bounds : List (ℕ × ℕ) := [(7180,1130),(7340,1156),(7576,1182),(7836,1220),(8104,1262),(8408,1305),(8760,1353),(9144,1411),(9320,1434),(9480,1456),(9576,1469),(9688,1481),(9920,1514),(10144,1550),(10420,1585),(10716,1627),(11052,1674),(11416,1727),(11820,1784),(12296,1847),(12536,1884)]
def c757tree : CapTree := (.slab .leaf .leaf)
theorem c757 : PaidIndex 29 757 := by
  have sub : c757bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps67u4.bounds)
  exact c757tree.paid (domain := p67.wheel) (blocks := c757bounds) (fun c h => Caps67u4.sound c (sub h)) 29 757 (by decide +kernel)
def c758bounds : List (ℕ × ℕ) := [(6916,1091),(7104,1119),(7312,1150),(7580,1183),(7880,1227),(8196,1275),(8592,1327),(8952,1382),(8992,1391),(9100,1405),(9180,1416),(9280,1429),(9484,1457),(9736,1489),(9988,1529),(10296,1568),(10644,1616),(11032,1671),(11440,1732),(11928,1796),(12008,1808)]
def c758tree : CapTree := (.slab .leaf .leaf)
theorem c758 : PaidIndex 29 758 := by
  have sub : c758bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps67u4.bounds)
  exact c758tree.paid (domain := p67.wheel) (blocks := c758bounds) (fun c h => Caps67u4.sound c (sub h)) 29 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(6772,1069),(6948,1096),(7132,1124),(7332,1154),(7604,1187),(7908,1231),(8232,1280),(8620,1332),(8760,1353),(8804,1359),(8908,1375),(9064,1399),(9244,1423),(9436,1451),(9688,1481),(9960,1521),(10252,1564),(10596,1610),(10968,1664),(11376,1722),(11500,1739)]
def c759tree : CapTree := (.slab .leaf .leaf)
theorem c759 : PaidIndex 29 759 := by
  have sub : c759bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps67u4.bounds)
  exact c759tree.paid (domain := p67.wheel) (blocks := c759bounds) (fun c h => Caps67u4.sound c (sub h)) 29 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(6612,1047),(6780,1070),(6960,1097),(7148,1126),(7348,1157),(7620,1189),(7920,1232),(8240,1282),(8560,1325),(8624,1333),(8704,1344),(8852,1366),(8988,1390),(9144,1411),(9328,1436),(9532,1464),(9784,1497),(10056,1536),(10372,1579),(10716,1627),(11088,1682),(11256,1705)]
def c760tree : CapTree := (.slab .leaf .leaf)
theorem c760 : PaidIndex 29 760 := by
  have sub : c760bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps67u4.bounds)
  exact c760tree.paid (domain := p67.wheel) (blocks := c760bounds) (fun c h => Caps67u4.sound c (sub h)) 29 760 (by decide +kernel)
def c761bounds : List (ℕ × ℕ) := [(6368,1010),(6540,1034),(6736,1063),(6944,1095),(7168,1129),(7416,1165),(7720,1206),(8064,1255),(8208,1277),(8332,1294),(8444,1308),(8488,1314),(8668,1338),(8856,1367),(9060,1397),(9280,1429),(9528,1463),(9820,1503),(10132,1549),(10508,1598),(10904,1657),(11016,1671)]
def c761tree : CapTree := (.slab .leaf .leaf)
theorem c761 : PaidIndex 29 761 := by
  have sub : c761bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps67u4.bounds)
  exact c761tree.paid (domain := p67.wheel) (blocks := c761bounds) (fun c h => Caps67u4.sound c (sub h)) 29 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(6120,975),(6292,1000),(6484,1028),(6692,1059),(6936,1093),(7200,1133),(7512,1176),(7880,1227),(7896,1229),(8040,1251),(8096,1261),(8192,1274),(8372,1298),(8592,1327),(8824,1362),(9060,1397),(9328,1436),(9644,1478),(9984,1528),(10388,1582),(10548,1602)]
def c762tree : CapTree := (.slab .leaf .leaf)
theorem c762 : PaidIndex 29 762 := by
  have sub : c762bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps67u4.bounds)
  exact c762tree.paid (domain := p67.wheel) (blocks := c762bounds) (fun c h => Caps67u4.sound c (sub h)) 29 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(5880,938),(6036,962),(6216,988),(6416,1017),(6636,1050),(6880,1086),(7148,1126),(7480,1170),(7576,1182),(7704,1202),(7764,1210),(7856,1223),(8020,1247),(8188,1273),(8384,1300),(8616,1331),(8860,1368),(9124,1407),(9424,1449),(9780,1496),(10104,1545)]
def c763tree : CapTree := (.slab .leaf .leaf)
theorem c763 : PaidIndex 29 763 := by
  have sub : c763bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps67u4.bounds)
  exact c763tree.paid (domain := p67.wheel) (blocks := c763bounds) (fun c h => Caps67u4.sound c (sub h)) 29 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(5644,904),(5808,927),(5996,954),(6192,985),(6416,1017),(6652,1054),(6936,1093),(7232,1138),(7240,1140),(7324,1153),(7448,1167),(7460,1167),(7620,1189),(7788,1214),(7972,1241),(8176,1271),(8400,1302),(8672,1339),(8952,1382),(9264,1427),(9640,1477),(9676,1480)]
def c764tree : CapTree := (.slab .leaf .leaf)
theorem c764 : PaidIndex 29 764 := by
  have sub : c764bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps67u4.bounds)
  exact c764tree.paid (domain := p67.wheel) (blocks := c764bounds) (fun c h => Caps67u4.sound c (sub h)) 29 764 (by decide +kernel)
def c765bounds : List (ℕ × ℕ) := [(5392,872),(5532,889),(5724,913),(5920,944),(6136,977),(6384,1012),(6648,1053),(6948,1096),(6960,1097),(7060,1112),(7144,1125),(7180,1130),(7308,1149),(7480,1170),(7668,1197),(7880,1227),(8100,1261),(8344,1297),(8656,1336),(8964,1384),(9268,1428)]
def c765tree : CapTree := (.slab .leaf .leaf)
theorem c765 : PaidIndex 29 765 := by
  have sub : c765bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps67u4.bounds)
  exact c765tree.paid (domain := p67.wheel) (blocks := c765bounds) (fun c h => Caps67u4.sound c (sub h)) 29 765 (by decide +kernel)
def c766bounds : List (ℕ × ℕ) := [(5188,840),(5312,859),(5448,880),(5632,902),(5836,933),(6060,967),(6316,1004),(6604,1046),(6668,1055),(6788,1072),(6848,1080),(6916,1091),(7056,1111),(7200,1133),(7348,1157),(7572,1181),(7804,1217),(8052,1254),(8332,1294),(8672,1339),(8876,1372)]
def c766tree : CapTree := (.slab .leaf .leaf)
theorem c766 : PaidIndex 29 766 := by
  have sub : c766bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps67u4.bounds)
  exact c766tree.paid (domain := p67.wheel) (blocks := c766bounds) (fun c h => Caps67u4.sound c (sub h)) 29 766 (by decide +kernel)
def c767bounds : List (ℕ × ℕ) := [(4996,810),(5128,830),(5268,851),(5420,876),(5616,901),(5840,934),(6096,970),(6396,1013),(6408,1015),(6520,1033),(6568,1041),(6640,1051),(6780,1070),(6936,1093),(7096,1118),(7264,1143),(7488,1171),(7728,1207),(8012,1246),(8324,1292),(8504,1318)]
def c767tree : CapTree := (.slab .leaf .leaf)
theorem c767 : PaidIndex 29 767 := by
  have sub : c767bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps67u4.bounds)
  exact c767tree.paid (domain := p67.wheel) (blocks := c767bounds) (fun c h => Caps67u4.sound c (sub h)) 29 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(4792,778),(4912,797),(5024,817),(5168,836),(5312,859),(5484,883),(5720,912),(5968,951),(6112,974),(6204,986),(6256,993),(6300,1001),(6412,1016),(6540,1034),(6668,1055),(6812,1076),(6976,1099),(7148,1126),(7324,1153),(7576,1182),(7844,1222),(8132,1266),(8144,1268)]
def c768tree : CapTree := (.slab .leaf .leaf)
theorem c768 : PaidIndex 29 768 := by
  have sub : c768bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps67u4.bounds)
  exact c768tree.paid (domain := p67.wheel) (blocks := c768bounds) (fun c h => Caps67u4.sound c (sub h)) 29 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(4620,748),(4740,771),(4864,791),(5004,812),(5164,835),(5344,862),(5548,892),(5804,926),(5868,937),(5964,949),(6040,963),(6048,965),(6144,979),(6268,995),(6408,1015),(6556,1037),(6724,1061),(6892,1088),(7084,1116),(7288,1147),(7532,1180),(7800,1215)]
def c769tree : CapTree := (.slab .leaf .leaf)
theorem c769 : PaidIndex 29 769 := by
  have sub : c769bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps67u4.bounds)
  exact c769tree.paid (domain := p67.wheel) (blocks := c769bounds) (fun c h => Caps67u4.sound c (sub h)) 29 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(4424,721),(4536,741),(4656,760),(4800,779),(4956,803),(5128,830),(5312,859),(5532,889),(5632,902),(5732,915),(5792,926),(5824,930),(5940,945),(6048,965),(6180,983),(6316,1004),(6480,1026),(6648,1053),(6852,1080),(7072,1113),(7308,1149),(7468,1169)]
def c770tree : CapTree := (.slab .leaf .leaf)
theorem c770 : PaidIndex 29 770 := by
  have sub : c770bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps67u4.bounds)
  exact c770tree.paid (domain := p67.wheel) (blocks := c770bounds) (fun c h => Caps67u4.sound c (sub h)) 29 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(4244,696),(4364,713),(4488,733),(4636,753),(4800,779),(4968,806),(5164,835),(5368,867),(5416,875),(5484,883),(5556,893),(5652,905),(5760,921),(5880,938),(6012,958),(6148,980),(6300,1001),(6480,1026),(6676,1056),(6892,1088),(7124,1123),(7156,1128)]
def c771tree : CapTree := (.slab .leaf .leaf)
theorem c771 : PaidIndex 29 771 := by
  have sub : c771bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps67u4.bounds)
  exact c771tree.paid (domain := p67.wheel) (blocks := c771bounds) (fun c h => Caps67u4.sound c (sub h)) 29 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5190,832),(5312,851),(5466,871),(5664,896),(5880,929),(6114,964),(6402,1003),(6706,1050),(6851,1073)]
def c772tree : CapTree := .leaf
theorem c772 : PaidIndex 29 772 := by
  have sub : c772bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps67u1.bounds)
  exact c772tree.paid (domain := p67.wheel) (blocks := c772bounds) (fun c h => Caps67u1.sound c (sub h)) 29 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(3842,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5880,929),(6152,968),(6470,1013),(6561,1030)]
def c773tree : CapTree := .leaf
theorem c773 : PaidIndex 29 773 := by
  have sub : c773bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps67u1.bounds)
  exact c773tree.paid (domain := p67.wheel) (blocks := c773bounds) (fun c h => Caps67u1.sound c (sub h)) 29 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(3796,623),(3960,645),(4112,672),(4310,698),(4508,732),(4740,766),(4794,774),(4899,789),(4904,790),(5026,808),(5176,828),(5328,853),(5534,878),(5756,912),(6006,948),(6284,988)]
def c774tree : CapTree := (.slab .leaf .leaf)
theorem c774 : PaidIndex 29 774 := by
  have sub : c774bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps67u1.bounds)
  exact c774tree.paid (domain := p67.wheel) (blocks := c774bounds) (fun c h => Caps67u1.sound c (sub h)) 29 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(3710,610),(3862,630),(4016,656),(4200,682),(4396,713),(4632,747),(4698,758),(4710,758),(4802,776),(4908,791),(5032,809),(5180,829),(5328,853),(5534,878),(5756,912),(6006,948),(6019,950)]
def c775tree : CapTree := (.slab .leaf .leaf)
theorem c775 : PaidIndex 29 775 := by
  have sub : c775bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps67u1.bounds)
  exact c775tree.paid (domain := p67.wheel) (blocks := c775bounds) (fun c h => Caps67u1.sound c (sub h)) 29 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(3638,599),(3782,619),(3946,644),(4112,672),(4326,700),(4552,737),(4601,742),(4622,744),(4720,763),(4838,780),(4960,799),(5112,819),(5280,844),(5468,872),(5710,903),(5890,933)]
def c776tree : CapTree := (.slab .leaf .leaf)
theorem c776 : PaidIndex 29 776 := by
  have sub : c776bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps67u1.bounds)
  exact c776tree.paid (domain := p67.wheel) (blocks := c776bounds) (fun c h => Caps67u1.sound c (sub h)) 29 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(3512,579),(3656,601),(3820,626),(3998,654),(4206,684),(4427,717),(4436,720),(4505,732),(4542,735),(4656,754),(4790,773),(4946,795),(5124,821),(5312,851),(5558,882),(5764,915)]
def c777tree : CapTree := (.slab .leaf .leaf)
theorem c777 : PaidIndex 29 777 := by
  have sub : c777bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps67u1.bounds)
  exact c777tree.paid (domain := p67.wheel) (blocks := c777bounds) (fun c h => Caps67u1.sound c (sub h)) 29 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(3347,556),(3458,574),(3586,593),(3750,615),(3940,643),(4142,675),(4242,689),(4321,700),(4346,705),(4442,723),(4566,738),(4712,759),(4860,783),(5026,808),(5228,836),(5450,869),(5521,877)]
def c778tree : CapTree := (.slab .leaf .leaf)
theorem c778 : PaidIndex 29 778 := by
  have sub : c778bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps67u1.bounds)
  exact c778tree.paid (domain := p67.wheel) (blocks := c778bounds) (fun c h => Caps67u1.sound c (sub h)) 29 778 (by decide +kernel)
def c779bounds : List (ℕ × ℕ) := [(3212,536),(3334,553),(3458,574),(3618,595),(3796,623),(3995,652),(4052,663),(4143,676),(4160,677),(4298,695),(4427,717),(4570,739),(4720,763),(4896,788),(5102,818),(5288,847)]
def c779tree : CapTree := (.slab .leaf .leaf)
theorem c779 : PaidIndex 29 779 := by
  have sub : c779bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps67u1.bounds)
  exact c779tree.paid (domain := p67.wheel) (blocks := c779bounds) (fun c h => Caps67u1.sound c (sub h)) 29 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(3108,516),(3212,536),(3336,554),(3462,575),(3630,597),(3820,626),(3908,637),(3974,651),(3998,654),(4086,669),(4206,684),(4344,704),(4482,727),(4643,750),(4806,777),(4996,804),(5064,813)]
def c780tree : CapTree := (.slab .leaf .leaf)
theorem c780 : PaidIndex 29 780 := by
  have sub : c780bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps67u1.bounds)
  exact c780tree.paid (domain := p67.wheel) (blocks := c780bounds) (fun c h => Caps67u1.sound c (sub h)) 29 780 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 29 j } := [⟨757, c757⟩,⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩,⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩,⟨765, c765⟩,⟨766, c766⟩,⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩,⟨779, c779⟩,⟨780, c780⟩]
def batch : PaidBatch 29 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow29Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow29Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c781bounds : List (ℕ × ℕ) := [(2882,483),(2892,484),(2910,486),(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4710,758),(4850,783)]
def c781tree : CapTree := .leaf
theorem c781 : PaidIndex 29 781 := by
  have sub : c781bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps67u1.bounds)
  exact c781tree.paid (domain := p67.wheel) (blocks := c781bounds) (fun c h => Caps67u1.sound c (sub h)) 29 781 (by decide +kernel)
def c782bounds : List (ℕ × ℕ) := [(2762,465),(2772,466),(2774,467),(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3766,617),(3894,635),(4020,657),(4164,678),(4334,702),(4504,731),(4645,752)]
def c782tree : CapTree := .leaf
theorem c782 : PaidIndex 29 782 := by
  have sub : c782bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps67u1.bounds)
  exact c782tree.paid (domain := p67.wheel) (blocks := c782bounds) (fun c h => Caps67u1.sound c (sub h)) 29 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(2750,464),(2880,482),(3014,504),(3158,528),(3334,553),(3444,571),(3505,578),(3542,585),(3660,602),(3792,622),(3946,644),(4106,671),(4310,698),(4449,724)]
def c783tree : CapTree := (.slab .leaf .leaf)
theorem c783 : PaidIndex 29 783 := by
  have sub : c783bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps67u1.bounds)
  exact c783tree.paid (domain := p67.wheel) (blocks := c783bounds) (fun c h => Caps67u1.sound c (sub h)) 29 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(2556,433),(2568,435),(2586,437),(2598,440),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3282,546),(3354,559),(3444,571),(3546,586),(3668,604),(3812,625),(3972,649),(4156,676),(4261,694)]
def c784tree : CapTree := .leaf
theorem c784 : PaidIndex 29 784 := by
  have sub : c784bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps67u1.bounds)
  exact c784tree.paid (domain := p67.wheel) (blocks := c784bounds) (fun c h => Caps67u1.sound c (sub h)) 29 784 (by decide +kernel)
def c785bounds : List (ℕ × ℕ) := [(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(4070,666),(4081,668)]
def c785tree : CapTree := .leaf
theorem c785 : PaidIndex 29 785 := by
  have sub : c785bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps67u1.bounds)
  exact c785tree.paid (domain := p67.wheel) (blocks := c785bounds) (fun c h => Caps67u1.sound c (sub h)) 29 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(2370,402),(2390,406),(2430,409),(2462,416),(2483,420),(2496,425),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3108,516),(3182,532),(3278,545),(3372,561),(3504,577),(3648,600),(3804,624),(3909,638)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 29 786 := by
  have sub : c786bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps67u1.bounds)
  exact c786tree.paid (domain := p67.wheel) (blocks := c786bounds) (fun c h => Caps67u1.sound c (sub h)) 29 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(2260,386),(2284,388),(2312,392),(2330,396),(2360,400),(2386,405),(2430,409),(2466,417),(2490,423),(2506,427),(2532,430),(2562,434),(2594,439),(2630,445),(2670,451),(2712,458),(2762,465),(2820,474),(2892,484),(2982,496),(3072,511),(3156,527),(3246,541),(3347,556),(3458,574),(3586,593),(3744,614)]
def c787tree : CapTree := .leaf
theorem c787 : PaidIndex 29 787 := by
  have sub : c787bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps67u1.bounds)
  exact c787tree.paid (domain := p67.wheel) (blocks := c787bounds) (fun c h => Caps67u1.sound c (sub h)) 29 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(2252,384),(2360,400),(2480,419),(2598,440),(2736,461),(2792,469),(2843,479),(2874,481),(2972,495),(3084,512),(3180,531),(3290,548),(3410,566),(3552,587),(3586,593)]
def c788tree : CapTree := (.slab .leaf .leaf)
theorem c788 : PaidIndex 29 788 := by
  have sub : c788bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps67u1.bounds)
  exact c788tree.paid (domain := p67.wheel) (blocks := c788bounds) (fun c h => Caps67u1.sound c (sub h)) 29 788 (by decide +kernel)
def c789bounds : List (ℕ × ℕ) := [(2160,371),(2256,385),(2370,402),(2490,423),(2618,444),(2674,452),(2726,461),(2746,463),(2826,475),(2934,489),(3054,508),(3162,529),(3288,547),(3428,569),(3434,570)]
def c789tree : CapTree := (.slab .leaf .leaf)
theorem c789 : PaidIndex 29 789 := by
  have sub : c789bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps67u1.bounds)
  exact c789tree.paid (domain := p67.wheel) (blocks := c789bounds) (fun c h => Caps67u1.sound c (sub h)) 29 789 (by decide +kernel)
def c790bounds : List (ℕ × ℕ) := [(2064,358),(2154,370),(2260,386),(2386,405),(2526,428),(2582,436),(2614,443),(2646,449),(2736,461),(2828,476),(2948,492),(3086,513),(3216,537),(3289,548)]
def c790tree : CapTree := (.slab .leaf .leaf)
theorem c790 : PaidIndex 29 790 := by
  have sub : c790bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps67u1.bounds)
  exact c790tree.paid (domain := p67.wheel) (blocks := c790bounds) (fun c h => Caps67u1.sound c (sub h)) 29 790 (by decide +kernel)
def c791bounds : List (ℕ × ℕ) := [(2016,351),(2100,362),(2194,377),(2322,394),(2466,417),(2507,428),(2526,428),(2598,440),(2680,453),(2774,467),(2892,484),(3014,504),(3150,524)]
def c791tree : CapTree := (.slab .leaf .leaf)
theorem c791 : PaidIndex 29 791 := by
  have sub : c791bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps67u1.bounds)
  exact c791tree.paid (domain := p67.wheel) (blocks := c791bounds) (fun c h => Caps67u1.sound c (sub h)) 29 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(1932,335),(1944,338),(1958,340),(1970,343),(1988,345),(2000,348),(2010,350),(2020,352),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2226,381),(2296,390),(2370,402),(2456,415),(2532,430),(2614,443),(2712,458),(2826,475),(2972,495),(3083,512)]
def c792tree : CapTree := .leaf
theorem c792 : PaidIndex 29 792 := by
  have sub : c792bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps67u1.bounds)
  exact c792tree.paid (domain := p67.wheel) (blocks := c792bounds) (fun c h => Caps67u1.sound c (sub h)) 29 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(1898,332),(1970,343),(2050,356),(2154,370),(2288,389),(2380,404),(2404,407),(2466,417),(2552,432),(2640,447),(2746,463),(2874,481),(3014,504),(3017,505)]
def c793tree : CapTree := (.slab .leaf .leaf)
theorem c793 : PaidIndex 29 793 := by
  have sub : c793bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps67u1.bounds)
  exact c793tree.paid (domain := p67.wheel) (blocks := c793bounds) (fun c h => Caps67u1.sound c (sub h)) 29 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(1824,319),(1890,329),(1962,341),(2034,354),(2132,367),(2256,385),(2274,387),(2306,391),(2342,398),(2436,410),(2506,427),(2594,439),(2686,454),(2802,471),(2890,484)]
def c794tree : CapTree := (.slab .leaf .leaf)
theorem c794 : PaidIndex 29 794 := by
  have sub : c794bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps67u1.bounds)
  exact c794tree.paid (domain := p67.wheel) (blocks := c794bounds) (fun c h => Caps67u1.sound c (sub h)) 29 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(1760,307),(1820,318),(1890,329),(1966,342),(2050,356),(2160,371),(2168,372),(2211,380),(2226,381),(2310,391),(2390,406),(2483,420),(2582,436),(2680,453),(2768,466)]
def c795tree : CapTree := (.slab .leaf .leaf)
theorem c795 : PaidIndex 29 795 := by
  have sub : c795bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps67u1.bounds)
  exact c795tree.paid (domain := p67.wheel) (blocks := c795bounds) (fun c h => Caps67u1.sound c (sub h)) 29 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(1688,295),(1756,306),(1824,319),(1896,331),(1982,344),(2064,358),(2076,360),(2102,363),(2121,366),(2154,370),(2202,379),(2284,388),(2370,402),(2466,417),(2562,434),(2651,451)]
def c796tree : CapTree := (.slab .leaf .leaf)
theorem c796 : PaidIndex 29 796 := by
  have sub : c796bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps67u1.bounds)
  exact c796tree.paid (domain := p67.wheel) (blocks := c796bounds) (fun c h => Caps67u1.sound c (sub h)) 29 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(1610,285),(1680,293),(1756,306),(1828,320),(1902,333),(1988,345),(1994,347),(2020,352),(2034,354),(2060,357),(2116,364),(2178,374),(2256,385),(2352,399),(2462,416),(2539,432)]
def c797tree : CapTree := (.slab .leaf .leaf)
theorem c797 : PaidIndex 29 797 := by
  have sub : c797bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps67u1.bounds)
  exact c797tree.paid (domain := p67.wheel) (blocks := c797bounds) (fun c h => Caps67u1.sound c (sub h)) 29 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(1552,275),(1606,284),(1682,294),(1764,308),(1850,323),(1898,332),(1940,337),(1944,338),(1950,339),(1982,344),(2020,352),(2064,358),(2126,366),(2194,377),(2288,389),(2390,406),(2431,410)]
def c798tree : CapTree := (.slab .leaf .leaf)
theorem c798 : PaidIndex 29 798 := by
  have sub : c798bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps67u1.bounds)
  exact c798tree.paid (domain := p67.wheel) (blocks := c798bounds) (fun c h => Caps67u1.sound c (sub h)) 29 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(1476,257),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2050,356),(2126,366),(2220,380),(2329,396)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 29 799 := by
  have sub : c799bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps67u1.bounds)
  exact c799tree.paid (domain := p67.wheel) (blocks := c799bounds) (fun c h => Caps67u1.sound c (sub h)) 29 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(1422,248),(1460,255),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2230,382)]
def c800tree : CapTree := .leaf
theorem c800 : PaidIndex 29 800 := by
  have sub : c800bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps67u1.bounds)
  exact c800tree.paid (domain := p67.wheel) (blocks := c800bounds) (fun c h => Caps67u1.sound c (sub h)) 29 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2064,358),(2136,368)]
def c801tree : CapTree := .leaf
theorem c801 : PaidIndex 29 801 := by
  have sub : c801bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps67u1.bounds)
  exact c801tree.paid (domain := p67.wheel) (blocks := c801bounds) (fun c h => Caps67u1.sound c (sub h)) 29 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(1314,229),(1346,235),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2046,356)]
def c802tree : CapTree := .leaf
theorem c802 : PaidIndex 29 802 := by
  have sub : c802bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps67u1.bounds)
  exact c802tree.paid (domain := p67.wheel) (blocks := c802bounds) (fun c h => Caps67u1.sound c (sub h)) 29 802 (by decide +kernel)
def c803bounds : List (ℕ × ℕ) := [(1254,220),(1284,225),(1322,231),(1362,237),(1404,245),(1448,252),(1490,260),(1535,267),(1562,276),(1584,281),(1610,285),(1650,289),(1692,296),(1742,304),(1784,313),(1830,321),(1890,329),(1958,340),(1959,341)]
def c803tree : CapTree := .leaf
theorem c803 : PaidIndex 29 803 := by
  have sub : c803bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps67u1.bounds)
  exact c803tree.paid (domain := p67.wheel) (blocks := c803bounds) (fun c h => Caps67u1.sound c (sub h)) 29 803 (by decide +kernel)
def c804bounds : List (ℕ × ℕ) := [(1202,212),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1488,259),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1756,306),(1812,316),(1872,326),(1877,328)]
def c804tree : CapTree := .leaf
theorem c804 : PaidIndex 29 804 := by
  have sub : c804bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c804bounds.Sublist Caps67u1.bounds)
  exact c804tree.paid (domain := p67.wheel) (blocks := c804bounds) (fun c h => Caps67u1.sound c (sub h)) 29 804 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 29 j } := [⟨781, c781⟩,⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩,⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩,⟨789, c789⟩,⟨790, c790⟩,⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩,⟨803, c803⟩,⟨804, c804⟩]
def batch : PaidBatch 29 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow29Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow29Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c805bounds : List (ℕ × ℕ) := [(1152,204),(1186,208),(1218,214),(1254,220),(1286,226),(1332,232),(1376,241),(1430,249),(1482,258),(1535,267),(1566,277),(1602,283),(1650,289),(1700,298),(1760,307),(1797,314)]
def c805tree : CapTree := .leaf
theorem c805 : PaidIndex 29 805 := by
  have sub : c805bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c805bounds.Sublist Caps67u1.bounds)
  exact c805tree.paid (domain := p67.wheel) (blocks := c805bounds) (fun c h => Caps67u1.sound c (sub h)) 29 805 (by decide +kernel)
def c806bounds : List (ℕ × ℕ) := [(1110,196),(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1652,290),(1706,299),(1722,300)]
def c806tree : CapTree := .leaf
theorem c806 : PaidIndex 29 806 := by
  have sub : c806bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c806bounds.Sublist Caps67u1.bounds)
  exact c806tree.paid (domain := p67.wheel) (blocks := c806bounds) (fun c h => Caps67u1.sound c (sub h)) 29 806 (by decide +kernel)
def c807bounds : List (ℕ × ℕ) := [(1084,192),(1110,196),(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1649,289)]
def c807tree : CapTree := .leaf
theorem c807 : PaidIndex 29 807 := by
  have sub : c807bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c807bounds.Sublist Caps67u1.bounds)
  exact c807tree.paid (domain := p67.wheel) (blocks := c807bounds) (fun c h => Caps67u1.sound c (sub h)) 29 807 (by decide +kernel)
def c808bounds : List (ℕ × ℕ) := [(1068,189),(1092,193),(1122,198),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1362,237),(1412,247),(1470,256),(1530,266),(1566,277),(1606,284),(1614,286)]
def c808tree : CapTree := .leaf
theorem c808 : PaidIndex 29 808 := by
  have sub : c808bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c808bounds.Sublist Caps67u1.bounds)
  exact c808tree.paid (domain := p67.wheel) (blocks := c808bounds) (fun c h => Caps67u1.sound c (sub h)) 29 808 (by decide +kernel)
def c809bounds : List (ℕ × ℕ) := [(1020,182),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1535,267),(1572,279),(1579,280)]
def c809tree : CapTree := .leaf
theorem c809 : PaidIndex 29 809 := by
  have sub : c809bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c809bounds.Sublist Caps67u1.bounds)
  exact c809tree.paid (domain := p67.wheel) (blocks := c809bounds) (fun c h => Caps67u1.sound c (sub h)) 29 809 (by decide +kernel)
def c810bounds : List (ℕ × ℕ) := [(980,175),(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1278,224),(1332,232),(1386,242),(1448,252),(1502,263),(1512,264)]
def c810tree : CapTree := .leaf
theorem c810 : PaidIndex 29 810 := by
  have sub : c810bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c810bounds.Sublist Caps67u1.bounds)
  exact c810tree.paid (domain := p67.wheel) (blocks := c810bounds) (fun c h => Caps67u1.sound c (sub h)) 29 810 (by decide +kernel)
def c811bounds : List (ℕ × ℕ) := [(936,168),(960,171),(980,175),(1008,179),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1232,217),(1284,225),(1344,234),(1404,245),(1449,253)]
def c811tree : CapTree := .leaf
theorem c811 : PaidIndex 29 811 := by
  have sub : c811bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c811bounds.Sublist Caps67u1.bounds)
  exact c811tree.paid (domain := p67.wheel) (blocks := c811bounds) (fun c h => Caps67u1.sound c (sub h)) 29 811 (by decide +kernel)
def c812bounds : List (ℕ × ℕ) := [(900,162),(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1346,235),(1387,243)]
def c812tree : CapTree := .leaf
theorem c812 : PaidIndex 29 812 := by
  have sub : c812bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c812bounds.Sublist Caps67u1.bounds)
  exact c812tree.paid (domain := p67.wheel) (blocks := c812bounds) (fun c h => Caps67u1.sound c (sub h)) 29 812 (by decide +kernel)
def c813bounds : List (ℕ × ℕ) := [(860,156),(872,158),(886,160),(902,163),(930,166),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1186,208),(1238,218),(1304,228),(1329,232)]
def c813tree : CapTree := .leaf
theorem c813 : PaidIndex 29 813 := by
  have sub : c813bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c813bounds.Sublist Caps67u1.bounds)
  exact c813tree.paid (domain := p67.wheel) (blocks := c813bounds) (fun c h => Caps67u1.sound c (sub h)) 29 813 (by decide +kernel)
def c814bounds : List (ℕ × ℕ) := [(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1230,216),(1273,224)]
def c814tree : CapTree := .leaf
theorem c814 : PaidIndex 29 814 := by
  have sub : c814bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c814bounds.Sublist Caps67u1.bounds)
  exact c814tree.paid (domain := p67.wheel) (blocks := c814bounds) (fun c h => Caps67u1.sound c (sub h)) 29 814 (by decide +kernel)
def c815bounds : List (ℕ × ℕ) := [(800,145),(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1219,215)]
def c815tree : CapTree := .leaf
theorem c815 : PaidIndex 29 815 := by
  have sub : c815bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c815bounds.Sublist Caps67u1.bounds)
  exact c815tree.paid (domain := p67.wheel) (blocks := c815bounds) (fun c h => Caps67u1.sound c (sub h)) 29 815 (by decide +kernel)
def c816bounds : List (ℕ × ℕ) := [(762,139),(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1167,206)]
def c816tree : CapTree := .leaf
theorem c816 : PaidIndex 29 816 := by
  have sub : c816bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c816bounds.Sublist Caps67u1.bounds)
  exact c816tree.paid (domain := p67.wheel) (blocks := c816bounds) (fun c h => Caps67u1.sound c (sub h)) 29 816 (by decide +kernel)
def c817bounds : List (ℕ × ℕ) := [(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1118,198)]
def c817tree : CapTree := .leaf
theorem c817 : PaidIndex 29 817 := by
  have sub : c817bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c817bounds.Sublist Caps67u1.bounds)
  exact c817tree.paid (domain := p67.wheel) (blocks := c817bounds) (fun c h => Caps67u1.sound c (sub h)) 29 817 (by decide +kernel)
def c818bounds : List (ℕ × ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1071,191)]
def c818tree : CapTree := .leaf
theorem c818 : PaidIndex 29 818 := by
  have sub : c818bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c818bounds.Sublist Caps67u1.bounds)
  exact c818tree.paid (domain := p67.wheel) (blocks := c818bounds) (fun c h => Caps67u1.sound c (sub h)) 29 818 (by decide +kernel)
def c819bounds : List (ℕ × ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(936,168),(976,174),(1020,182),(1026,184)]
def c819tree : CapTree := .leaf
theorem c819 : PaidIndex 29 819 := by
  have sub : c819bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c819bounds.Sublist Caps67u1.bounds)
  exact c819tree.paid (domain := p67.wheel) (blocks := c819bounds) (fun c h => Caps67u1.sound c (sub h)) 29 819 (by decide +kernel)
def c820bounds : List (ℕ × ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(976,174),(982,176)]
def c820tree : CapTree := .leaf
theorem c820 : PaidIndex 29 820 := by
  have sub : c820bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c820bounds.Sublist Caps67u1.bounds)
  exact c820tree.paid (domain := p67.wheel) (blocks := c820bounds) (fun c h => Caps67u1.sound c (sub h)) 29 820 (by decide +kernel)
def c821bounds : List (ℕ × ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(941,169)]
def c821tree : CapTree := .leaf
theorem c821 : PaidIndex 29 821 := by
  have sub : c821bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c821bounds.Sublist Caps67u1.bounds)
  exact c821tree.paid (domain := p67.wheel) (blocks := c821bounds) (fun c h => Caps67u1.sound c (sub h)) 29 821 (by decide +kernel)
def c822bounds : List (ℕ × ℕ) := [(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(872,158),(901,163)]
def c822tree : CapTree := .leaf
theorem c822 : PaidIndex 29 822 := by
  have sub : c822bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c822bounds.Sublist Caps67u1.bounds)
  exact c822tree.paid (domain := p67.wheel) (blocks := c822bounds) (fun c h => Caps67u1.sound c (sub h)) 29 822 (by decide +kernel)
def c823bounds : List (ℕ × ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(863,157)]
def c823tree : CapTree := .leaf
theorem c823 : PaidIndex 29 823 := by
  have sub : c823bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c823bounds.Sublist Caps67u1.bounds)
  exact c823tree.paid (domain := p67.wheel) (blocks := c823bounds) (fun c h => Caps67u1.sound c (sub h)) 29 823 (by decide +kernel)
def c824bounds : List (ℕ × ℕ) := [(576,108),(586,109),(596,111),(608,113),(620,115),(642,118),(660,122),(678,125),(702,129),(726,133),(756,138),(788,143),(818,150),(845,154)]
def c824tree : CapTree := .leaf
theorem c824 : PaidIndex 29 824 := by
  have sub : c824bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c824bounds.Sublist Caps67u1.bounds)
  exact c824tree.paid (domain := p67.wheel) (blocks := c824bounds) (fun c h => Caps67u1.sound c (sub h)) 29 824 (by decide +kernel)
def c825bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(818,150),(827,151)]
def c825tree : CapTree := .leaf
theorem c825 : PaidIndex 29 825 := by
  have sub : c825bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c825bounds.Sublist Caps67u1.bounds)
  exact c825tree.paid (domain := p67.wheel) (blocks := c825bounds) (fun c h => Caps67u1.sound c (sub h)) 29 825 (by decide +kernel)
def c826bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(792,144)]
def c826tree : CapTree := .leaf
theorem c826 : PaidIndex 29 826 := by
  have sub : c826bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c826bounds.Sublist Caps67u1.bounds)
  exact c826tree.paid (domain := p67.wheel) (blocks := c826bounds) (fun c h => Caps67u1.sound c (sub h)) 29 826 (by decide +kernel)
def c827bounds : List (ℕ × ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(758,139)]
def c827tree : CapTree := .leaf
theorem c827 : PaidIndex 29 827 := by
  have sub : c827bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c827bounds.Sublist Caps67u1.bounds)
  exact c827tree.paid (domain := p67.wheel) (blocks := c827bounds) (fun c h => Caps67u1.sound c (sub h)) 29 827 (by decide +kernel)
def c828bounds : List (ℕ × ℕ) := [(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(686,127),(720,132),(726,133)]
def c828tree : CapTree := .leaf
theorem c828 : PaidIndex 29 828 := by
  have sub : c828bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c828bounds.Sublist Caps67u1.bounds)
  exact c828tree.paid (domain := p67.wheel) (blocks := c828bounds) (fun c h => Caps67u1.sound c (sub h)) 29 828 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 29 j } := [⟨805, c805⟩,⟨806, c806⟩,⟨807, c807⟩,⟨808, c808⟩,⟨809, c809⟩,⟨810, c810⟩,⟨811, c811⟩,⟨812, c812⟩,⟨813, c813⟩,⟨814, c814⟩,⟨815, c815⟩,⟨816, c816⟩,⟨817, c817⟩,⟨818, c818⟩,⟨819, c819⟩,⟨820, c820⟩,⟨821, c821⟩,⟨822, c822⟩,⟨823, c823⟩,⟨824, c824⟩,⟨825, c825⟩,⟨826, c826⟩,⟨827, c827⟩,⟨828, c828⟩]
def batch : PaidBatch 29 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow29Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow29Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c829bounds : List (ℕ × ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(686,127),(696,129)]
def c829tree : CapTree := .leaf
theorem c829 : PaidIndex 29 829 := by
  have sub : c829bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c829bounds.Sublist Caps67u1.bounds)
  exact c829tree.paid (domain := p67.wheel) (blocks := c829bounds) (fun c h => Caps67u1.sound c (sub h)) 29 829 (by decide +kernel)
def c830bounds : List (ℕ × ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(650,120),(666,124)]
def c830tree : CapTree := .leaf
theorem c830 : PaidIndex 29 830 := by
  have sub : c830bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c830bounds.Sublist Caps67u1.bounds)
  exact c830tree.paid (domain := p67.wheel) (blocks := c830bounds) (fun c h => Caps67u1.sound c (sub h)) 29 830 (by decide +kernel)
def c831bounds : List (ℕ × ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(638,118)]
def c831tree : CapTree := .leaf
theorem c831 : PaidIndex 29 831 := by
  have sub : c831bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c831bounds.Sublist Caps67u1.bounds)
  exact c831tree.paid (domain := p67.wheel) (blocks := c831bounds) (fun c h => Caps67u1.sound c (sub h)) 29 831 (by decide +kernel)
def c832bounds : List (ℕ × ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(611,114)]
def c832tree : CapTree := .leaf
theorem c832 : PaidIndex 29 832 := by
  have sub : c832bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c832bounds.Sublist Caps67u1.bounds)
  exact c832tree.paid (domain := p67.wheel) (blocks := c832bounds) (fun c h => Caps67u1.sound c (sub h)) 29 832 (by decide +kernel)
def c833bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(585,109)]
def c833tree : CapTree := .leaf
theorem c833 : PaidIndex 29 833 := by
  have sub : c833bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c833bounds.Sublist Caps67u1.bounds)
  exact c833tree.paid (domain := p67.wheel) (blocks := c833bounds) (fun c h => Caps67u1.sound c (sub h)) 29 833 (by decide +kernel)
def c834bounds : List (ℕ × ℕ) := [(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(561,106)]
def c834tree : CapTree := .leaf
theorem c834 : PaidIndex 29 834 := by
  have sub : c834bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c834bounds.Sublist Caps67u1.bounds)
  exact c834tree.paid (domain := p67.wheel) (blocks := c834bounds) (fun c h => Caps67u1.sound c (sub h)) 29 834 (by decide +kernel)
def c835bounds : List (ℕ × ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(537,101)]
def c835tree : CapTree := .leaf
theorem c835 : PaidIndex 29 835 := by
  have sub : c835bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c835bounds.Sublist Caps67u1.bounds)
  exact c835tree.paid (domain := p67.wheel) (blocks := c835bounds) (fun c h => Caps67u1.sound c (sub h)) 29 835 (by decide +kernel)
def c836bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(514,97)]
def c836tree : CapTree := .leaf
theorem c836 : PaidIndex 29 836 := by
  have sub : c836bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c836bounds.Sublist Caps67u1.bounds)
  exact c836tree.paid (domain := p67.wheel) (blocks := c836bounds) (fun c h => Caps67u1.sound c (sub h)) 29 836 (by decide +kernel)
def c837bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(493,94)]
def c837tree : CapTree := .leaf
theorem c837 : PaidIndex 29 837 := by
  have sub : c837bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c837bounds.Sublist Caps67u1.bounds)
  exact c837tree.paid (domain := p67.wheel) (blocks := c837bounds) (fun c h => Caps67u1.sound c (sub h)) 29 837 (by decide +kernel)
def c838bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(410,78),(422,80),(438,83),(450,86),(462,88),(472,90)]
def c838tree : CapTree := .leaf
theorem c838 : PaidIndex 29 838 := by
  have sub : c838bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c838bounds.Sublist Caps67u1.bounds)
  exact c838tree.paid (domain := p67.wheel) (blocks := c838bounds) (fun c h => Caps67u1.sound c (sub h)) 29 838 (by decide +kernel)
def c839bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(390,74),(398,77),(410,78),(426,81),(440,84),(452,87)]
def c839tree : CapTree := .leaf
theorem c839 : PaidIndex 29 839 := by
  have sub : c839bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c839bounds.Sublist Caps67u1.bounds)
  exact c839tree.paid (domain := p67.wheel) (blocks := c839bounds) (fun c h => Caps67u1.sound c (sub h)) 29 839 (by decide +kernel)
def c840bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(410,78),(432,82),(442,85)]
def c840tree : CapTree := .leaf
theorem c840 : PaidIndex 29 840 := by
  have sub : c840bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c840bounds.Sublist Caps67u1.bounds)
  exact c840tree.paid (domain := p67.wheel) (blocks := c840bounds) (fun c h => Caps67u1.sound c (sub h)) 29 840 (by decide +kernel)
def c841bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(420,79),(433,83)]
def c841tree : CapTree := .leaf
theorem c841 : PaidIndex 29 841 := by
  have sub : c841bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c841bounds.Sublist Caps67u1.bounds)
  exact c841tree.paid (domain := p67.wheel) (blocks := c841bounds) (fun c h => Caps67u1.sound c (sub h)) 29 841 (by decide +kernel)
def c842bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(362,69),(378,72),(396,76),(415,79)]
def c842tree : CapTree := .leaf
theorem c842 : PaidIndex 29 842 := by
  have sub : c842bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c842bounds.Sublist Caps67u1.bounds)
  exact c842tree.paid (domain := p67.wheel) (blocks := c842bounds) (fun c h => Caps67u1.sound c (sub h)) 29 842 (by decide +kernel)
def c843bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70),(392,75),(397,77)]
def c843tree : CapTree := .leaf
theorem c843 : PaidIndex 29 843 := by
  have sub : c843bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c843bounds.Sublist Caps67u1.bounds)
  exact c843tree.paid (domain := p67.wheel) (blocks := c843bounds) (fun c h => Caps67u1.sound c (sub h)) 29 843 (by decide +kernel)
def c844bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(380,73)]
def c844tree : CapTree := .leaf
theorem c844 : PaidIndex 29 844 := by
  have sub : c844bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c844bounds.Sublist Caps67u1.bounds)
  exact c844tree.paid (domain := p67.wheel) (blocks := c844bounds) (fun c h => Caps67u1.sound c (sub h)) 29 844 (by decide +kernel)
def c845bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(364,70)]
def c845tree : CapTree := .leaf
theorem c845 : PaidIndex 29 845 := by
  have sub : c845bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c845bounds.Sublist Caps67u1.bounds)
  exact c845tree.paid (domain := p67.wheel) (blocks := c845bounds) (fun c h => Caps67u1.sound c (sub h)) 29 845 (by decide +kernel)
def c846bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(349,67)]
def c846tree : CapTree := .leaf
theorem c846 : PaidIndex 29 846 := by
  have sub : c846bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c846bounds.Sublist Caps67u1.bounds)
  exact c846tree.paid (domain := p67.wheel) (blocks := c846bounds) (fun c h => Caps67u1.sound c (sub h)) 29 846 (by decide +kernel)
def c847bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(334,65)]
def c847tree : CapTree := .leaf
theorem c847 : PaidIndex 29 847 := by
  have sub : c847bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c847bounds.Sublist Caps67u1.bounds)
  exact c847tree.paid (domain := p67.wheel) (blocks := c847bounds) (fun c h => Caps67u1.sound c (sub h)) 29 847 (by decide +kernel)
def c848bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(266,53),(278,56),(296,58),(318,62),(320,63)]
def c848tree : CapTree := .leaf
theorem c848 : PaidIndex 29 848 := by
  have sub : c848bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c848bounds.Sublist Caps67u1.bounds)
  exact c848tree.paid (domain := p67.wheel) (blocks := c848bounds) (fun c h => Caps67u1.sound c (sub h)) 29 848 (by decide +kernel)
def c849bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(278,56),(300,59),(307,61)]
def c849tree : CapTree := .leaf
theorem c849 : PaidIndex 29 849 := by
  have sub : c849bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c849bounds.Sublist Caps67u1.bounds)
  exact c849tree.paid (domain := p67.wheel) (blocks := c849bounds) (fun c h => Caps67u1.sound c (sub h)) 29 849 (by decide +kernel)
def c850bounds : List (ℕ × ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(294,58)]
def c850tree : CapTree := .leaf
theorem c850 : PaidIndex 29 850 := by
  have sub : c850bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c850bounds.Sublist Caps67u1.bounds)
  exact c850tree.paid (domain := p67.wheel) (blocks := c850bounds) (fun c h => Caps67u1.sound c (sub h)) 29 850 (by decide +kernel)
def c851bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(281,57)]
def c851tree : CapTree := .leaf
theorem c851 : PaidIndex 29 851 := by
  have sub : c851bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c851bounds.Sublist Caps67u1.bounds)
  exact c851tree.paid (domain := p67.wheel) (blocks := c851bounds) (fun c h => Caps67u1.sound c (sub h)) 29 851 (by decide +kernel)
def c852bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(269,54)]
def c852tree : CapTree := .leaf
theorem c852 : PaidIndex 29 852 := by
  have sub : c852bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c852bounds.Sublist Caps67u1.bounds)
  exact c852tree.paid (domain := p67.wheel) (blocks := c852bounds) (fun c h => Caps67u1.sound c (sub h)) 29 852 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 29 j } := [⟨829, c829⟩,⟨830, c830⟩,⟨831, c831⟩,⟨832, c832⟩,⟨833, c833⟩,⟨834, c834⟩,⟨835, c835⟩,⟨836, c836⟩,⟨837, c837⟩,⟨838, c838⟩,⟨839, c839⟩,⟨840, c840⟩,⟨841, c841⟩,⟨842, c842⟩,⟨843, c843⟩,⟨844, c844⟩,⟨845, c845⟩,⟨846, c846⟩,⟨847, c847⟩,⟨848, c848⟩,⟨849, c849⟩,⟨850, c850⟩,⟨851, c851⟩,⟨852, c852⟩]
def batch : PaidBatch 29 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow29Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow29Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c853bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(258,52)]
def c853tree : CapTree := .leaf
theorem c853 : PaidIndex 29 853 := by
  have sub : c853bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c853bounds.Sublist Caps67u1.bounds)
  exact c853tree.paid (domain := p67.wheel) (blocks := c853bounds) (fun c h => Caps67u1.sound c (sub h)) 29 853 (by decide +kernel)
def c854bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(247,51)]
def c854tree : CapTree := .leaf
theorem c854 : PaidIndex 29 854 := by
  have sub : c854bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c854bounds.Sublist Caps67u1.bounds)
  exact c854tree.paid (domain := p67.wheel) (blocks := c854bounds) (fun c h => Caps67u1.sound c (sub h)) 29 854 (by decide +kernel)
def c855bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(237,48)]
def c855tree : CapTree := .leaf
theorem c855 : PaidIndex 29 855 := by
  have sub : c855bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c855bounds.Sublist Caps67u1.bounds)
  exact c855tree.paid (domain := p67.wheel) (blocks := c855bounds) (fun c h => Caps67u1.sound c (sub h)) 29 855 (by decide +kernel)
def c856bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(232,48)]
def c856tree : CapTree := .leaf
theorem c856 : PaidIndex 29 856 := by
  have sub : c856bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c856bounds.Sublist Caps67u1.bounds)
  exact c856tree.paid (domain := p67.wheel) (blocks := c856bounds) (fun c h => Caps67u1.sound c (sub h)) 29 856 (by decide +kernel)
def c857bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(218,46),(227,47)]
def c857tree : CapTree := .leaf
theorem c857 : PaidIndex 29 857 := by
  have sub : c857bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c857bounds.Sublist Caps67u1.bounds)
  exact c857tree.paid (domain := p67.wheel) (blocks := c857bounds) (fun c h => Caps67u1.sound c (sub h)) 29 857 (by decide +kernel)
def c858bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(217,46)]
def c858tree : CapTree := .leaf
theorem c858 : PaidIndex 29 858 := by
  have sub : c858bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c858bounds.Sublist Caps67u1.bounds)
  exact c858tree.paid (domain := p67.wheel) (blocks := c858bounds) (fun c h => Caps67u1.sound c (sub h)) 29 858 (by decide +kernel)
def c859bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(208,43)]
def c859tree : CapTree := .leaf
theorem c859 : PaidIndex 29 859 := by
  have sub : c859bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c859bounds.Sublist Caps67u1.bounds)
  exact c859tree.paid (domain := p67.wheel) (blocks := c859bounds) (fun c h => Caps67u1.sound c (sub h)) 29 859 (by decide +kernel)
def c860bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(199,42)]
def c860tree : CapTree := .leaf
theorem c860 : PaidIndex 29 860 := by
  have sub : c860bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c860bounds.Sublist Caps67u1.bounds)
  exact c860tree.paid (domain := p67.wheel) (blocks := c860bounds) (fun c h => Caps67u1.sound c (sub h)) 29 860 (by decide +kernel)
def c861bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(191,41)]
def c861tree : CapTree := .leaf
theorem c861 : PaidIndex 29 861 := by
  have sub : c861bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c861bounds.Sublist Caps67u1.bounds)
  exact c861tree.paid (domain := p67.wheel) (blocks := c861bounds) (fun c h => Caps67u1.sound c (sub h)) 29 861 (by decide +kernel)
def c862bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(183,39)]
def c862tree : CapTree := .leaf
theorem c862 : PaidIndex 29 862 := by
  have sub : c862bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c862bounds.Sublist Caps67u1.bounds)
  exact c862tree.paid (domain := p67.wheel) (blocks := c862bounds) (fun c h => Caps67u1.sound c (sub h)) 29 862 (by decide +kernel)
def c863bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(175,37)]
def c863tree : CapTree := .leaf
theorem c863 : PaidIndex 29 863 := by
  have sub : c863bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c863bounds.Sublist Caps67u1.bounds)
  exact c863tree.paid (domain := p67.wheel) (blocks := c863bounds) (fun c h => Caps67u1.sound c (sub h)) 29 863 (by decide +kernel)
def c864bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36)]
def c864tree : CapTree := .leaf
theorem c864 : PaidIndex 29 864 := by
  have sub : c864bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c864bounds.Sublist Caps67u1.bounds)
  exact c864tree.paid (domain := p67.wheel) (blocks := c864bounds) (fun c h => Caps67u1.sound c (sub h)) 29 864 (by decide +kernel)
def c865bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(158,34),(161,35)]
def c865tree : CapTree := .leaf
theorem c865 : PaidIndex 29 865 := by
  have sub : c865bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c865bounds.Sublist Caps67u1.bounds)
  exact c865tree.paid (domain := p67.wheel) (blocks := c865bounds) (fun c h => Caps67u1.sound c (sub h)) 29 865 (by decide +kernel)
def c866bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(154,33)]
def c866tree : CapTree := .leaf
theorem c866 : PaidIndex 29 866 := by
  have sub : c866bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c866bounds.Sublist Caps67u1.bounds)
  exact c866tree.paid (domain := p67.wheel) (blocks := c866bounds) (fun c h => Caps67u1.sound c (sub h)) 29 866 (by decide +kernel)
def c867bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(147,32)]
def c867tree : CapTree := .leaf
theorem c867 : PaidIndex 29 867 := by
  have sub : c867bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c867bounds.Sublist Caps67u1.bounds)
  exact c867tree.paid (domain := p67.wheel) (blocks := c867bounds) (fun c h => Caps67u1.sound c (sub h)) 29 867 (by decide +kernel)
def c868bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(136,29),(141,31)]
def c868tree : CapTree := .leaf
theorem c868 : PaidIndex 29 868 := by
  have sub : c868bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c868bounds.Sublist Caps67u1.bounds)
  exact c868tree.paid (domain := p67.wheel) (blocks := c868bounds) (fun c h => Caps67u1.sound c (sub h)) 29 868 (by decide +kernel)
def c869bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28),(135,29)]
def c869tree : CapTree := .leaf
theorem c869 : PaidIndex 29 869 := by
  have sub : c869bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c869bounds.Sublist Caps67u1.bounds)
  exact c869tree.paid (domain := p67.wheel) (blocks := c869bounds) (fun c h => Caps67u1.sound c (sub h)) 29 869 (by decide +kernel)
def c870bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28)]
def c870tree : CapTree := .leaf
theorem c870 : PaidIndex 29 870 := by
  have sub : c870bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c870bounds.Sublist Caps67u1.bounds)
  exact c870tree.paid (domain := p67.wheel) (blocks := c870bounds) (fun c h => Caps67u1.sound c (sub h)) 29 870 (by decide +kernel)
def c871bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(124,27)]
def c871tree : CapTree := .leaf
theorem c871 : PaidIndex 29 871 := by
  have sub : c871bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c871bounds.Sublist Caps67u1.bounds)
  exact c871tree.paid (domain := p67.wheel) (blocks := c871bounds) (fun c h => Caps67u1.sound c (sub h)) 29 871 (by decide +kernel)
def c872bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(122,27)]
def c872tree : CapTree := .leaf
theorem c872 : PaidIndex 29 872 := by
  have sub : c872bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c872bounds.Sublist Caps67u1.bounds)
  exact c872tree.paid (domain := p67.wheel) (blocks := c872bounds) (fun c h => Caps67u1.sound c (sub h)) 29 872 (by decide +kernel)
def c873bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(119,26)]
def c873tree : CapTree := .leaf
theorem c873 : PaidIndex 29 873 := by
  have sub : c873bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c873bounds.Sublist Caps67u1.bounds)
  exact c873tree.paid (domain := p67.wheel) (blocks := c873bounds) (fun c h => Caps67u1.sound c (sub h)) 29 873 (by decide +kernel)
def c874bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(114,25)]
def c874tree : CapTree := .leaf
theorem c874 : PaidIndex 29 874 := by
  have sub : c874bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c874bounds.Sublist Caps67u1.bounds)
  exact c874tree.paid (domain := p67.wheel) (blocks := c874bounds) (fun c h => Caps67u1.sound c (sub h)) 29 874 (by decide +kernel)
def c936bounds : List (ℕ × ℕ) := [(9,4),(10,4)]
def c936tree : CapTree := (.slab (.slab (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.slab (.slab (.cut .leaf .leaf) .leaf) .leaf))
theorem c936 : PaidIndex 29 936 := by
  have sub : c936bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c936bounds.Sublist Caps67u1.bounds)
  exact c936tree.paid (domain := p67.wheel) (blocks := c936bounds) (fun c h => Caps67u1.sound c (sub h)) 29 936 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 29 j } := [⟨853, c853⟩,⟨854, c854⟩,⟨855, c855⟩,⟨856, c856⟩,⟨857, c857⟩,⟨858, c858⟩,⟨859, c859⟩,⟨860, c860⟩,⟨861, c861⟩,⟨862, c862⟩,⟨863, c863⟩,⟨864, c864⟩,⟨865, c865⟩,⟨866, c866⟩,⟨867, c867⟩,⟨868, c868⟩,⟨869, c869⟩,⟨870, c870⟩,⟨871, c871⟩,⟨872, c872⟩,⟨873, c873⟩,⟨874, c874⟩,⟨936, c936⟩]
def batch : PaidBatch 29 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 23 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow29Part05
