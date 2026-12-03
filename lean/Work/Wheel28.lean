import AllLayers
import Caps67u1
import Caps67u10
import Caps67u4
import LegendreP2.Proofs.H25.Registry
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow28Part00
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c718bounds : List (ℕ × ℕ) := [(16940,2535),(17180,2568),(17460,2606),(17760,2648),(18090,2693),(18480,2743),(18930,2803),(19410,2870),(19930,2944),(20500,3023),(21190,3106),(21900,3212),(22720,3322),(23080,3370),(23250,3389),(23420,3413),(23600,3438),(23670,3446),(23770,3465),(23880,3479),(23980,3489),(24230,3521),(24490,3558),(24750,3594),(25030,3634),(25310,3674),(25630,3715),(26010,3763),(26460,3819),(26940,3885),(27430,3956),(27990,4028),(28590,4109),(29280,4198),(30040,4299),(30880,4411),(31800,4533),(32810,4670)]
def c718tree : CapTree := (.slab .leaf .leaf)
theorem c718 : PaidIndex 28 718 := by
  have sub : c718bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c718bounds.Sublist Caps67u10.bounds)
  exact c718tree.paid (domain := p67.wheel) (blocks := c718bounds) (fun c h => Caps67u10.sound c (sub h)) 28 718 (by decide +kernel)
def c719bounds : List (ℕ × ℕ) := [(16260,2442),(16410,2465),(16590,2489),(16810,2517),(17030,2550),(17300,2584),(17590,2625),(17890,2668),(18220,2715),(18630,2764),(19060,2827),(19570,2891),(20110,2970),(20750,3051),(21470,3149),(22120,3241),(22170,3249),(22260,3257),(22340,3270),(22400,3282),(22450,3290),(22500,3298),(22580,3304),(22690,3317),(22820,3333),(22920,3352),(22960,3355),(23070,3367),(23250,3389),(23430,3415),(23610,3440),(23810,3468),(24020,3497),(24270,3529),(24540,3564),(24860,3604),(25170,3652),(25540,3698),(25920,3751),(26360,3807),(26830,3871),(27300,3941),(27810,4010),(28420,4084),(29050,4174),(29810,4268),(30640,4378),(31500,4490)]
def c719tree : CapTree := (.slab .leaf .leaf)
theorem c719 : PaidIndex 28 719 := by
  have sub : c719bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c719bounds.Sublist Caps67u10.bounds)
  exact c719tree.paid (domain := p67.wheel) (blocks := c719bounds) (fun c h => Caps67u10.sound c (sub h)) 28 719 (by decide +kernel)
def c720bounds : List (ℕ × ℕ) := [(15700,2362),(15890,2391),(16120,2419),(16350,2454),(16590,2489),(16870,2527),(17190,2570),(17560,2618),(17920,2674),(18360,2730),(18820,2797),(19390,2867),(20020,2953),(20720,3048),(21330,3129),(21420,3145),(21510,3155),(21520,3158),(21600,3172),(21690,3183),(21790,3198),(21900,3212),(22020,3227),(22070,3236),(22160,3246),(22330,3268),(22470,3293),(22680,3313),(22860,3342),(23100,3371),(23350,3406),(23630,3443),(23920,3485),(24260,3527),(24630,3575),(25020,3632),(25440,3689),(25920,3751),(26470,3822),(27070,3903),(27690,3992),(28400,4082),(29190,4186),(30100,4305),(30250,4330)]
def c720tree : CapTree := (.slab .leaf .leaf)
theorem c720 : PaidIndex 28 720 := by
  have sub : c720bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c720bounds.Sublist Caps67u10.bounds)
  exact c720tree.paid (domain := p67.wheel) (blocks := c720bounds) (fun c h => Caps67u10.sound c (sub h)) 28 720 (by decide +kernel)
def c721bounds : List (ℕ × ℕ) := [(15050,2274),(15150,2291),(15280,2308),(15420,2328),(15620,2349),(15820,2379),(16050,2409),(16290,2446),(16540,2482),(16830,2520),(17130,2563),(17500,2610),(17880,2666),(18300,2723),(18770,2789),(19290,2858),(19910,2940),(20590,3033),(20800,3059),(21220,3114),(21260,3118),(21710,3187),(22210,3255),(22800,3329),(23440,3417),(24200,3514),(24220,3519),(24620,3573),(24830,3601),(25020,3632),(25440,3689),(25920,3751),(26480,3824),(27090,3905),(27720,3994),(28440,4088),(29050,4174)]
def c721tree : CapTree := (.slab .leaf (.slab .leaf .leaf))
theorem c721 : PaidIndex 28 721 := by
  have sub : c721bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c721bounds.Sublist Caps67u10.bounds)
  exact c721tree.paid (domain := p67.wheel) (blocks := c721bounds) (fun c h => Caps67u10.sound c (sub h)) 28 721 (by decide +kernel)
def c722bounds : List (ℕ × ℕ) := [(14540,2199),(14720,2225),(14920,2252),(15090,2281),(15280,2308),(15520,2338),(15780,2373),(16080,2415),(16390,2461),(16720,2508),(17080,2559),(17520,2613),(17980,2680),(18520,2751),(19140,2833),(19650,2905),(19690,2911),(19740,2916),(19800,2922),(19830,2929),(19850,2932),(19910,2940),(19960,2949),(20040,2956),(20100,2968),(20190,2978),(20280,2991),(20350,3003),(20410,3011),(20430,3014),(20540,3027),(20650,3043),(20800,3059),(20970,3080),(21190,3106),(21370,3138),(21560,3165),(21770,3194),(21990,3223),(22260,3257),(22500,3298),(22820,3333),(23150,3380),(23570,3429),(24000,3492),(24460,3555),(24930,3622),(25460,3692),(26070,3771),(26760,3861),(27480,3962),(27890,4018)]
def c722tree : CapTree := (.slab .leaf .leaf)
theorem c722 : PaidIndex 28 722 := by
  have sub : c722bounds ⊆ Caps67u10.bounds := List.Sublist.subset (by decide +kernel : c722bounds.Sublist Caps67u10.bounds)
  exact c722tree.paid (domain := p67.wheel) (blocks := c722bounds) (fun c h => Caps67u10.sound c (sub h)) 28 722 (by decide +kernel)
def c723bounds : List (ℕ × ℕ) := [(14288,2119),(14772,2188),(15316,2263),(15920,2346),(16616,2439),(17428,2545),(18364,2670),(19280,2797),(19408,2813),(19620,2844),(19728,2859),(20220,2925),(20796,2999),(21408,3084),(22084,3175),(22812,3275),(23640,3383),(24580,3506),(25580,3645),(26700,3794),(26780,3806)]
def c723tree : CapTree := (.slab .leaf .leaf)
theorem c723 : PaidIndex 28 723 := by
  have sub : c723bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c723bounds.Sublist Caps67u4.bounds)
  exact c723tree.paid (domain := p67.wheel) (blocks := c723bounds) (fun c h => Caps67u4.sound c (sub h)) 28 723 (by decide +kernel)
def c724bounds : List (ℕ × ℕ) := [(13744,2048),(14236,2114),(14772,2188),(15384,2272),(16060,2366),(16860,2470),(17740,2593),(18576,2700),(18804,2728),(18864,2741),(19024,2766),(19524,2832),(20092,2907),(20724,2990),(21432,3086),(22216,3191),(23056,3308),(24004,3433),(25064,3574),(25716,3665)]
def c724tree : CapTree := (.slab .leaf .leaf)
theorem c724 : PaidIndex 28 724 := by
  have sub : c724bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c724bounds.Sublist Caps67u4.bounds)
  exact c724tree.paid (domain := p67.wheel) (blocks := c724bounds) (fun c h => Caps67u4.sound c (sub h)) 28 724 (by decide +kernel)
def c725bounds : List (ℕ × ℕ) := [(13184,1973),(13612,2028),(14080,2094),(14584,2166),(15168,2244),(15840,2334),(16604,2437),(17492,2554),(17776,2597),(18136,2640),(18184,2648),(18636,2708),(19164,2776),(19688,2854),(20268,2932),(20928,3019),(21660,3116),(22476,3226),(23376,3348),(24380,3482),(24692,3524)]
def c725tree : CapTree := (.slab .leaf .leaf)
theorem c725 : PaidIndex 28 725 := by
  have sub : c725bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c725bounds.Sublist Caps67u4.bounds)
  exact c725tree.paid (domain := p67.wheel) (blocks := c725bounds) (fun c h => Caps67u4.sound c (sub h)) 28 725 (by decide +kernel)
def c726bounds : List (ℕ × ℕ) := [(12684,1902),(13080,1955),(13536,2017),(14028,2087),(14568,2163),(15192,2246),(15888,2342),(16684,2450),(17080,2502),(17436,2547),(17444,2549),(17840,2604),(18296,2663),(18820,2731),(19384,2809),(19956,2892),(20612,2979),(21364,3077),(22180,3188),(23076,3311),(23712,3392)]
def c726tree : CapTree := (.slab .leaf .leaf)
theorem c726 : PaidIndex 28 726 := by
  have sub : c726bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c726bounds.Sublist Caps67u4.bounds)
  exact c726tree.paid (domain := p67.wheel) (blocks := c726bounds) (fun c h => Caps67u4.sound c (sub h)) 28 726 (by decide +kernel)
def c727bounds : List (ℕ × ℕ) := [(12480,1873),(12904,1930),(13360,1995),(13892,2066),(14468,2148),(15096,2237),(15840,2334),(16676,2449),(16768,2458),(16784,2461),(17192,2513),(17640,2573),(18140,2641),(18688,2716),(19284,2798),(19932,2887),(20652,2984),(21468,3092),(22396,3214),(22768,3269)]
def c727tree : CapTree := (.slab .leaf .leaf)
theorem c727 : PaidIndex 28 727 := by
  have sub : c727bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c727bounds.Sublist Caps67u4.bounds)
  exact c727tree.paid (domain := p67.wheel) (blocks := c727bounds) (fun c h => Caps67u4.sound c (sub h)) 28 727 (by decide +kernel)
def c728bounds : List (ℕ × ℕ) := [(12264,1841),(12672,1900),(13132,1963),(13664,2035),(14252,2117),(14892,2208),(15664,2307),(16440,2414),(16456,2418),(16840,2468),(17280,2526),(17736,2591),(18276,2660),(18864,2741),(19488,2829),(20204,2923),(21028,3031),(21924,3153),(22312,3205)]
def c728tree : CapTree := (.slab .leaf .leaf)
theorem c728 : PaidIndex 28 728 := by
  have sub : c728bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c728bounds.Sublist Caps67u4.bounds)
  exact c728tree.paid (domain := p67.wheel) (blocks := c728bounds) (fun c h => Caps67u4.sound c (sub h)) 28 728 (by decide +kernel)
def c729bounds : List (ℕ × ℕ) := [(11760,1777),(12124,1826),(12528,1883),(13012,1946),(13560,2021),(14184,2106),(14860,2203),(15672,2308),(15800,2330),(16120,2372),(16156,2376),(16548,2429),(16968,2487),(17460,2551),(18024,2625),(18640,2709),(19344,2803),(20104,2909),(20948,3023),(21864,3144)]
def c729tree : CapTree := (.slab .leaf .leaf)
theorem c729 : PaidIndex 28 729 := by
  have sub : c729bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c729bounds.Sublist Caps67u4.bounds)
  exact c729tree.paid (domain := p67.wheel) (blocks := c729bounds) (fun c h => Caps67u4.sound c (sub h)) 28 729 (by decide +kernel)
def c730bounds : List (ℕ × ℕ) := [(11304,1713),(11632,1758),(12040,1809),(12480,1873),(12960,1941),(13516,2016),(14152,2102),(14852,2201),(15168,2244),(15464,2284),(15500,2288),(15796,2329),(16176,2378),(16600,2436),(17072,2500),(17620,2571),(18220,2653),(18884,2744),(19620,2844),(20416,2954),(20992,3026)]
def c730tree : CapTree := (.slab .leaf .leaf)
theorem c730 : PaidIndex 28 730 := by
  have sub : c730bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c730bounds.Sublist Caps67u4.bounds)
  exact c730tree.paid (domain := p67.wheel) (blocks := c730bounds) (fun c h => Caps67u4.sound c (sub h)) 28 730 (by decide +kernel)
def c731bounds : List (ℕ × ℕ) := [(10896,1655),(11228,1701),(11600,1753),(12048,1810),(12516,1880),(13072,1954),(13692,2041),(14404,2137),(14580,2165),(14860,2203),(14904,2210),(15192,2246),(15564,2296),(15948,2352),(16412,2410),(16912,2480),(17500,2556),(18168,2645),(18900,2746),(19700,2856),(20160,2916)]
def c731tree : CapTree := (.slab .leaf .leaf)
theorem c731 : PaidIndex 28 731 := by
  have sub : c731bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c731bounds.Sublist Caps67u4.bounds)
  exact c731tree.paid (domain := p67.wheel) (blocks := c731bounds) (fun c h => Caps67u4.sound c (sub h)) 28 731 (by decide +kernel)
def c732bounds : List (ℕ × ℕ) := [(10516,1599),(10840,1647),(11200,1698),(11604,1754),(12084,1818),(12616,1893),(13200,1975),(13900,2068),(14044,2089),(14328,2126),(14364,2130),(14688,2178),(15020,2227),(15428,2278),(15880,2340),(16396,2408),(16960,2486),(17632,2572),(18384,2674),(19224,2787),(19356,2806)]
def c732tree : CapTree := (.slab .leaf .leaf)
theorem c732 : PaidIndex 28 732 := by
  have sub : c732bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c732bounds.Sublist Caps67u4.bounds)
  exact c732tree.paid (domain := p67.wheel) (blocks := c732bounds) (fun c h => Caps67u4.sound c (sub h)) 28 732 (by decide +kernel)
def c733bounds : List (ℕ × ℕ) := [(10084,1542),(10388,1582),(10724,1630),(11088,1682),(11508,1740),(12000,1806),(12528,1883),(13156,1966),(13488,2012),(13748,2049),(13776,2052),(14044,2089),(14376,2133),(14732,2184),(15108,2238),(15560,2295),(16052,2364),(16616,2439),(17276,2525),(18024,2625),(18588,2701)]
def c733tree : CapTree := (.slab .leaf .leaf)
theorem c733 : PaidIndex 28 733 := by
  have sub : c733bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c733bounds.Sublist Caps67u4.bounds)
  exact c733tree.paid (domain := p67.wheel) (blocks := c733bounds) (fun c h => Caps67u4.sound c (sub h)) 28 733 (by decide +kernel)
def c734bounds : List (ℕ × ℕ) := [(9744,1490),(10020,1534),(10368,1578),(10748,1633),(11160,1693),(11632,1758),(12200,1832),(12824,1921),(12960,1941),(13200,1975),(13244,1981),(13492,2013),(13820,2057),(14188,2107),(14568,2163),(14992,2221),(15484,2286),(16044,2361),(16660,2446),(17376,2540),(17848,2605)]
def c734tree : CapTree := (.slab .leaf .leaf)
theorem c734 : PaidIndex 28 734 := by
  have sub : c734bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c734bounds.Sublist Caps67u4.bounds)
  exact c734tree.paid (domain := p67.wheel) (blocks := c734bounds) (fun c h => Caps67u4.sound c (sub h)) 28 734 (by decide +kernel)
def c735bounds : List (ℕ × ℕ) := [(9352,1440),(9644,1478),(9972,1525),(10356,1576),(10772,1637),(11240,1703),(11760,1777),(12364,1859),(12484,1874),(12736,1907),(12752,1911),(13044,1952),(13364,1996),(13716,2045),(14116,2099),(14544,2160),(15012,2226),(15576,2297),(16204,2384),(16912,2480),(17140,2509)]
def c735tree : CapTree := (.slab .leaf .leaf)
theorem c735 : PaidIndex 28 735 := by
  have sub : c735bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c735bounds.Sublist Caps67u4.bounds)
  exact c735tree.paid (domain := p67.wheel) (blocks := c735bounds) (fun c h => Caps67u4.sound c (sub h)) 28 735 (by decide +kernel)
def c736bounds : List (ℕ × ℕ) := [(8980,1388),(9240,1421),(9524,1462),(9868,1507),(10236,1562),(10672,1619),(11132,1689),(11676,1762),(11980,1804),(12228,1836),(12244,1838),(12484,1874),(12764,1913),(13080,1955),(13424,2004),(13820,2057),(14260,2118),(14736,2185),(15272,2258),(15880,2340),(16456,2418)]
def c736tree : CapTree := (.slab .leaf .leaf)
theorem c736 : PaidIndex 28 736 := by
  have sub : c736bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c736bounds.Sublist Caps67u4.bounds)
  exact c736tree.paid (domain := p67.wheel) (blocks := c736bounds) (fun c h => Caps67u4.sound c (sub h)) 28 736 (by decide +kernel)
def c737bounds : List (ℕ × ℕ) := [(8700,1343),(8964,1384),(9260,1426),(9604,1473),(9984,1528),(10432,1588),(10932,1660),(11504,1739),(11528,1743),(11740,1775),(11772,1781),(12020,1808),(12324,1850),(12660,1897),(13032,1950),(13452,2007),(13944,2072),(14468,2148),(15028,2228),(15712,2315),(15804,2331)]
def c737tree : CapTree := (.slab .leaf .leaf)
theorem c737 : PaidIndex 28 737 := by
  have sub : c737bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c737bounds.Sublist Caps67u4.bounds)
  exact c737tree.paid (domain := p67.wheel) (blocks := c737bounds) (fun c h => Caps67u4.sound c (sub h)) 28 737 (by decide +kernel)
def c738bounds : List (ℕ × ℕ) := [(8344,1297),(8616,1331),(8908,1375),(9240,1421),(9608,1474),(10016,1533),(10508,1598),(11064,1677),(11084,1681),(11300,1712),(11320,1715),(11556,1746),(11820,1784),(12124,1826),(12480,1873),(12888,1928),(13344,1991),(13860,2061),(14428,2141),(15040,2229),(15176,2246)]
def c738tree : CapTree := (.slab .leaf .leaf)
theorem c738 : PaidIndex 28 738 := by
  have sub : c738bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c738bounds.Sublist Caps67u4.bounds)
  exact c738tree.paid (domain := p67.wheel) (blocks := c738bounds) (fun c h => Caps67u4.sound c (sub h)) 28 738 (by decide +kernel)
def c739bounds : List (ℕ × ℕ) := [(8040,1251),(8268,1286),(8536,1322),(8832,1364),(9160,1413),(9548,1465),(9976,1527),(10480,1596),(10672,1619),(10884,1652),(10888,1653),(11112,1686),(11372,1721),(11648,1761),(11980,1804),(12348,1855),(12760,1912),(13200,1975),(13712,2044),(14312,2123),(14572,2164)]
def c739tree : CapTree := (.slab .leaf .leaf)
theorem c739 : PaidIndex 28 739 := by
  have sub : c739bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c739bounds.Sublist Caps67u4.bounds)
  exact c739tree.paid (domain := p67.wheel) (blocks := c739bounds) (fun c h => Caps67u4.sound c (sub h)) 28 739 (by decide +kernel)
def c740bounds : List (ℕ × ℕ) := [(7728,1207),(7956,1238),(8192,1274),(8476,1312),(8800,1358),(9132,1409),(9528,1463),(9972,1525),(10228,1560),(10424,1586),(10464,1594),(10644,1616),(10852,1650),(11088,1682),(11360,1719),(11676,1762),(12048,1810),(12448,1868),(12904,1930),(13400,2001),(13972,2078),(13992,2081)]
def c740tree : CapTree := (.slab .leaf .leaf)
theorem c740 : PaidIndex 28 740 := by
  have sub : c740bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c740bounds.Sublist Caps67u4.bounds)
  exact c740tree.paid (domain := p67.wheel) (blocks := c740bounds) (fun c h => Caps67u4.sound c (sub h)) 28 740 (by decide +kernel)
def c741bounds : List (ℕ × ℕ) := [(7460,1167),(7692,1200),(7948,1237),(8220,1278),(8536,1322),(8900,1373),(9300,1432),(9780,1496),(9852,1506),(10020,1534),(10064,1538),(10228,1560),(10460,1593),(10720,1629),(11008,1670),(11308,1714),(11648,1761),(12064,1814),(12508,1879),(13024,1948),(13436,2005)]
def c741tree : CapTree := (.slab .leaf .leaf)
theorem c741 : PaidIndex 28 741 := by
  have sub : c741bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps67u4.bounds)
  exact c741tree.paid (domain := p67.wheel) (blocks := c741bounds) (fun c h => Caps67u4.sound c (sub h)) 28 741 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨718, c718⟩,⟨719, c719⟩,⟨720, c720⟩,⟨721, c721⟩,⟨722, c722⟩,⟨723, c723⟩,⟨724, c724⟩,⟨725, c725⟩,⟨726, c726⟩,⟨727, c727⟩,⟨728, c728⟩,⟨729, c729⟩,⟨730, c730⟩,⟨731, c731⟩,⟨732, c732⟩,⟨733, c733⟩,⟨734, c734⟩,⟨735, c735⟩,⟨736, c736⟩,⟨737, c737⟩,⟨738, c738⟩,⟨739, c739⟩,⟨740, c740⟩,⟨741, c741⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow28Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow28Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c742bounds : List (ℕ × ℕ) := [(7152,1127),(7332,1154),(7580,1183),(7856,1223),(8144,1268),(8488,1314),(8868,1370),(9288,1430),(9452,1453),(9640,1477),(9676,1480),(9852,1506),(10068,1539),(10340,1573),(10644,1616),(10964,1663),(11304,1713),(11700,1766),(12184,1828),(12696,1904),(12900,1929)]
def c742tree : CapTree := (.slab .leaf .leaf)
theorem c742 : PaidIndex 28 742 := by
  have sub : c742bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps67u4.bounds)
  exact c742tree.paid (domain := p67.wheel) (blocks := c742bounds) (fun c h => Caps67u4.sound c (sub h)) 28 742 (by decide +kernel)
def c743bounds : List (ℕ × ℕ) := [(7036,1109),(7232,1138),(7480,1170),(7772,1210),(8076,1257),(8416,1307),(8824,1362),(9272,1428),(9280,1429),(9300,1432),(9456,1454),(9688,1481),(9948,1518),(10216,1558),(10520,1600),(10844,1648),(11204,1699),(11608,1755),(12088,1819),(12388,1861)]
def c743tree : CapTree := (.slab .leaf .leaf)
theorem c743 : PaidIndex 28 743 := by
  have sub : c743bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps67u4.bounds)
  exact c743tree.paid (domain := p67.wheel) (blocks := c743bounds) (fun c h => Caps67u4.sound c (sub h)) 28 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(6908,1090),(7108,1120),(7324,1153),(7608,1188),(7924,1234),(8260,1285),(8684,1340),(9092,1404),(9120,1406),(9264,1427),(9456,1454),(9708,1485),(9968,1524),(10272,1565),(10624,1613),(10996,1668),(11412,1726),(11908,1792),(12140,1827)]
def c744tree : CapTree := (.slab .leaf .leaf)
theorem c744 : PaidIndex 28 744 := by
  have sub : c744bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps67u4.bounds)
  exact c744tree.paid (domain := p67.wheel) (blocks := c744bounds) (fun c h => Caps67u4.sound c (sub h)) 28 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(6628,1049),(6808,1075),(7004,1104),(7208,1136),(7468,1169),(7776,1211),(8100,1261),(8488,1314),(8744,1350),(8900,1373),(8916,1377),(8944,1380),(9060,1397),(9240,1421),(9436,1451),(9688,1481),(9960,1521),(10252,1564),(10596,1610),(10968,1664),(11376,1722),(11824,1786),(11896,1791)]
def c745tree : CapTree := (.slab .leaf .leaf)
theorem c745 : PaidIndex 28 745 := by
  have sub : c745bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps67u4.bounds)
  exact c745tree.paid (domain := p67.wheel) (blocks := c745bounds) (fun c h => Caps67u4.sound c (sub h)) 28 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(6408,1015),(6584,1044),(6788,1072),(7012,1106),(7260,1142),(7580,1183),(7940,1235),(8328,1293),(8400,1302),(8560,1325),(8600,1328),(8744,1350),(8932,1379),(9132,1409),(9352,1440),(9632,1475),(9952,1519),(10304,1569),(10700,1625),(11116,1687),(11424,1728)]
def c746tree : CapTree := (.slab .leaf .leaf)
theorem c746 : PaidIndex 28 746 := by
  have sub : c746bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps67u4.bounds)
  exact c746tree.paid (domain := p67.wheel) (blocks := c746bounds) (fun c h => Caps67u4.sound c (sub h)) 28 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(6136,977),(6284,999),(6452,1023),(6640,1051),(6864,1082),(7096,1118),(7340,1156),(7660,1196),(8020,1247),(8048,1253),(8152,1269),(8260,1285),(8268,1286),(8400,1302),(8560,1325),(8744,1350),(8932,1379),(9132,1409),(9352,1440),(9632,1475),(9952,1519),(10304,1569),(10700,1625),(10968,1664)]
def c747tree : CapTree := (.slab .leaf .leaf)
theorem c747 : PaidIndex 28 747 := by
  have sub : c747bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps67u4.bounds)
  exact c747tree.paid (domain := p67.wheel) (blocks := c747bounds) (fun c h => Caps67u4.sound c (sub h)) 28 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(5952,947),(6128,976),(6328,1005),(6556,1037),(6808,1075),(7088,1117),(7404,1163),(7780,1213),(7788,1214),(7940,1235),(7948,1237),(8100,1261),(8268,1286),(8480,1313),(8724,1347),(8964,1384),(9244,1423),(9568,1468),(9952,1519),(10376,1580),(10532,1601)]
def c748tree : CapTree := (.slab .leaf .leaf)
theorem c748 : PaidIndex 28 748 := by
  have sub : c748bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps67u4.bounds)
  exact c748tree.paid (domain := p67.wheel) (blocks := c748bounds) (fun c h => Caps67u4.sound c (sub h)) 28 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(5720,912),(5880,938),(6048,965),(6248,992),(6472,1025),(6724,1061),(6996,1103),(7300,1148),(7460,1167),(7596,1185),(7644,1193),(7728,1207),(7888,1228),(8048,1253),(8220,1278),(8412,1306),(8656,1336),(8908,1375),(9168,1415),(9480,1456),(9852,1506),(10112,1547)]
def c749tree : CapTree := (.slab .leaf .leaf)
theorem c749 : PaidIndex 28 749 := by
  have sub : c749bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps67u4.bounds)
  exact c749tree.paid (domain := p67.wheel) (blocks := c749bounds) (fun c h => Caps67u4.sound c (sub h)) 28 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(5492,885),(5676,908),(5880,938),(6100,972),(6352,1008),(6636,1050),(6960,1097),(7180,1130),(7308,1149),(7320,1151),(7348,1157),(7468,1169),(7656,1195),(7864,1225),(8076,1257),(8324,1292),(8620,1332),(8944,1380),(9288,1430),(9712,1486)]
def c750tree : CapTree := (.slab .leaf .leaf)
theorem c750 : PaidIndex 28 750 := by
  have sub : c750bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps67u4.bounds)
  exact c750tree.paid (domain := p67.wheel) (blocks := c750bounds) (fun c h => Caps67u4.sound c (sub h)) 28 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(5280,853),(5416,875),(5596,897),(5808,927),(6036,962),(6292,1000),(6580,1043),(6908,1090),(7028,1108),(7068,1113),(7152,1127),(7288,1147),(7468,1169),(7672,1198),(7908,1231),(8152,1269),(8444,1308),(8764,1355),(9120,1406),(9324,1435)]
def c751tree : CapTree := (.slab .leaf .leaf)
theorem c751 : PaidIndex 28 751 := by
  have sub : c751bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps67u4.bounds)
  exact c751tree.paid (domain := p67.wheel) (blocks := c751bounds) (fun c h => Caps67u4.sound c (sub h)) 28 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(5108,825),(5260,850),(5416,875),(5616,901),(5856,935),(6120,975),(6420,1018),(6644,1052),(6760,1068),(6780,1070),(6796,1074),(6928,1092),(7084,1116),(7256,1141),(7468,1169),(7704,1202),(7972,1241),(8256,1284),(8612,1330),(8956,1383)]
def c752tree : CapTree := (.slab .leaf .leaf)
theorem c752 : PaidIndex 28 752 := by
  have sub : c752bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps67u4.bounds)
  exact c752tree.paid (domain := p67.wheel) (blocks := c752bounds) (fun c h => Caps67u4.sound c (sub h)) 28 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(4908,796),(5040,818),(5188,840),(5356,864),(5548,892),(5784,924),(6044,964),(6348,1007),(6396,1013),(6516,1031),(6532,1034),(6640,1051),(6780,1070),(6936,1093),(7104,1119),(7284,1146),(7504,1175),(7772,1210),(8052,1254),(8380,1299),(8600,1328)]
def c753tree : CapTree := (.slab .leaf .leaf)
theorem c753 : PaidIndex 28 753 := by
  have sub : c753bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps67u4.bounds)
  exact c753tree.paid (domain := p67.wheel) (blocks := c753bounds) (fun c h => Caps67u4.sound c (sub h)) 28 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(4728,769),(4860,790),(5008,813),(5176,837),(5364,865),(5596,897),(5860,936),(6136,977),(6148,980),(6256,993),(6280,998),(6396,1013),(6540,1034),(6692,1059),(6872,1083),(7060,1112),(7264,1143),(7512,1176),(7800,1215),(8116,1263),(8256,1284)]
def c754tree : CapTree := (.slab .leaf .leaf)
theorem c754 : PaidIndex 28 754 := by
  have sub : c754bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps67u4.bounds)
  exact c754tree.paid (domain := p67.wheel) (blocks := c754bounds) (fun c h => Caps67u4.sound c (sub h)) 28 754 (by decide +kernel)
def c755bounds : List (ℕ × ℕ) := [(4528,740),(4644,757),(4788,777),(4932,801),(5108,825),(5280,853),(5484,883),(5740,917),(5888,940),(5992,953),(6024,960),(6040,963),(6096,970),(6208,987),(6328,1005),(6468,1024),(6612,1047),(6780,1070),(6972,1098),(7168,1129),(7392,1161),(7668,1197),(7928,1235)]
def c755tree : CapTree := (.slab .leaf .leaf)
theorem c755 : PaidIndex 28 755 := by
  have sub : c755bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps67u4.bounds)
  exact c755tree.paid (domain := p67.wheel) (blocks := c755bounds) (fun c h => Caps67u4.sound c (sub h)) 28 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(4372,715),(4492,734),(4636,753),(4792,778),(4956,803),(5136,831),(5344,862),(5596,897),(5668,907),(5760,921),(5808,927),(5860,936),(5988,952),(6104,973),(6248,992),(6408,1015),(6568,1041),(6752,1067),(6960,1097),(7188,1131),(7464,1168),(7612,1189)]
def c756tree : CapTree := (.slab .leaf .leaf)
theorem c756 : PaidIndex 28 756 := by
  have sub : c756bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps67u4.bounds)
  exact c756tree.paid (domain := p67.wheel) (blocks := c756bounds) (fun c h => Caps67u4.sound c (sub h)) 28 756 (by decide +kernel)
def c757bounds : List (ℕ × ℕ) := [(4200,690),(4340,708),(4456,731),(4628,751),(4800,779),(4984,809),(5188,840),(5400,874),(5416,875),(5488,884),(5584,895),(5588,895),(5720,912),(5836,933),(5988,952),(6136,977),(6300,1001),(6484,1028),(6688,1058),(6916,1091),(7156,1128),(7312,1150)]
def c757tree : CapTree := (.slab .leaf .leaf)
theorem c757 : PaidIndex 28 757 := by
  have sub : c757bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps67u4.bounds)
  exact c757tree.paid (domain := p67.wheel) (blocks := c757bounds) (fun c h => Caps67u4.sound c (sub h)) 28 757 (by decide +kernel)
def c758bounds : List (ℕ × ℕ) := [(4048,669),(4164,685),(4324,705),(4476,732),(4648,758),(4836,786),(5044,819),(5236,846),(5280,853),(5312,859),(5368,867),(5388,871),(5484,883),(5608,899),(5756,920),(5920,944),(6096,970),(6292,1000),(6516,1031),(6760,1068),(7020,1107)]
def c758tree : CapTree := (.slab .leaf .leaf)
theorem c758 : PaidIndex 28 758 := by
  have sub : c758bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps67u4.bounds)
  exact c758tree.paid (domain := p67.wheel) (blocks := c758bounds) (fun c h => Caps67u4.sound c (sub h)) 28 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(3908,637),(3940,643),(3970,648),(3995,652),(4020,657),(4040,661),(4060,664),(4082,668),(4106,671),(4142,675),(4176,681),(4230,687),(4302,696),(4366,708),(4427,717),(4494,728),(4570,739),(4646,752),(4728,764),(4806,777),(4908,791),(5012,807),(5136,824),(5282,845),(5450,869),(5664,896),(5888,932),(6172,969),(6478,1015),(6740,1054)]
def c759tree : CapTree := .leaf
theorem c759 : PaidIndex 28 759 := by
  have sub : c759bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps67u1.bounds)
  exact c759tree.paid (domain := p67.wheel) (blocks := c759bounds) (fun c h => Caps67u1.sound c (sub h)) 28 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(3820,626),(3842,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5880,929),(6152,968),(6470,1013),(6604,1036)]
def c760tree : CapTree := .leaf
theorem c760 : PaidIndex 28 760 := by
  have sub : c760bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps67u1.bounds)
  exact c760tree.paid (domain := p67.wheel) (blocks := c760bounds) (fun c h => Caps67u1.sound c (sub h)) 28 760 (by decide +kernel)
def c761bounds : List (ℕ × ℕ) := [(3796,623),(3962,646),(4126,674),(4334,702),(4552,737),(4800,775),(4890,786),(4961,800),(5010,806),(5138,825),(5286,846),(5466,871),(5690,901),(5944,937),(6246,979),(6472,1014)]
def c761tree : CapTree := (.slab .leaf .leaf)
theorem c761 : PaidIndex 28 761 := by
  have sub : c761bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps67u1.bounds)
  exact c761tree.paid (domain := p67.wheel) (blocks := c761bounds) (fun c h => Caps67u1.sound c (sub h)) 28 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(3656,601),(3804,624),(3972,649),(4164,678),(4380,710),(4632,747),(4690,757),(4770,770),(4800,775),(4928,793),(5068,814),(5234,837),(5420,864),(5652,895),(5910,934),(6210,976),(6214,977)]
def c762tree : CapTree := (.slab .leaf .leaf)
theorem c762 : PaidIndex 28 762 := by
  have sub : c762bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps67u1.bounds)
  exact c762tree.paid (domain := p67.wheel) (blocks := c762bounds) (fun c h => Caps67u1.sound c (sub h)) 28 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(3518,581),(3666,603),(3840,628),(4026,658),(4246,690),(4482,727),(4504,731),(4586,742),(4632,747),(4746,768),(4892,787),(5042,811),(5228,836),(5432,867),(5690,901),(5967,943)]
def c763tree : CapTree := (.slab .leaf .leaf)
theorem c763 : PaidIndex 28 763 := by
  have sub : c763bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps67u1.bounds)
  exact c763tree.paid (domain := p67.wheel) (blocks := c763bounds) (fun c h => Caps67u1.sound c (sub h)) 28 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(3372,561),(3512,579),(3666,603),(3842,629),(4036,660),(4254,692),(4346,705),(4410,715),(4442,723),(4566,738),(4712,759),(4860,783),(5026,808),(5228,836),(5450,869),(5726,906),(5730,907)]
def c764tree : CapTree := (.slab .leaf .leaf)
theorem c764 : PaidIndex 28 764 := by
  have sub : c764bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps67u1.bounds)
  exact c764tree.paid (domain := p67.wheel) (blocks := c764bounds) (fun c h => Caps67u1.sound c (sub h)) 28 764 (by decide +kernel)
def c765bounds : List (ℕ × ℕ) := [(3260,542),(3376,562),(3520,582),(3684,607),(3894,635),(4112,672),(4176,681),(4240,689),(4308,697),(4430,719),(4580,740),(4734,765),(4908,791),(5118,820),(5348,855),(5502,876)]
def c765tree : CapTree := (.slab .leaf .leaf)
theorem c765 : PaidIndex 28 765 := by
  have sub : c765bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps67u1.bounds)
  exact c765tree.paid (domain := p67.wheel) (blocks := c765bounds) (fun c h => Caps67u1.sound c (sub h)) 28 765 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨742, c742⟩,⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩,⟨755, c755⟩,⟨756, c756⟩,⟨757, c757⟩,⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩,⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩,⟨765, c765⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow28Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow28Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c766bounds : List (ℕ × ℕ) := [(3140,523),(3260,542),(3390,563),(3542,585),(3716,612),(3932,642),(4010,655),(4076,668),(4104,670),(4224,686),(4356,706),(4494,728),(4643,750),(4802,776),(4984,803),(5192,833),(5283,846)]
def c766tree : CapTree := (.slab .leaf .leaf)
theorem c766 : PaidIndex 28 766 := by
  have sub : c766bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps67u1.bounds)
  exact c766tree.paid (domain := p67.wheel) (blocks := c766bounds) (fun c h => Caps67u1.sound c (sub h)) 28 766 (by decide +kernel)
def c767bounds : List (ℕ × ℕ) := [(2940,490),(2960,494),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4710,758),(4924,792),(5073,816)]
def c767tree : CapTree := .leaf
theorem c767 : PaidIndex 28 767 := by
  have sub : c767bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps67u1.bounds)
  exact c767tree.paid (domain := p67.wheel) (blocks := c767bounds) (fun c h => Caps67u1.sound c (sub h)) 28 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(2924,487),(3054,508),(3170,530),(3320,550),(3500,576),(3700,608),(3704,609),(3768,618),(3796,623),(3912,638),(4026,658),(4160,677),(4314,699),(4458,725),(4640,749),(4838,780),(4872,785)]
def c768tree : CapTree := (.slab .leaf .leaf)
theorem c768 : PaidIndex 28 768 := by
  have sub : c768bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps67u1.bounds)
  exact c768tree.paid (domain := p67.wheel) (blocks := c768bounds) (fun c h => Caps67u1.sound c (sub h)) 28 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(2808,472),(2940,490),(3086,513),(3236,539),(3400,565),(3566,589),(3612,594),(3623,597),(3666,603),(3786,620),(3920,640),(4052,663),(4208,685),(4386,712),(4606,742),(4678,756)]
def c769tree : CapTree := (.slab .leaf .leaf)
theorem c769 : PaidIndex 28 769 := by
  have sub : c769bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps67u1.bounds)
  exact c769tree.paid (domain := p67.wheel) (blocks := c769bounds) (fun c h => Caps67u1.sound c (sub h)) 28 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(2694,456),(2816,473),(2960,494),(3126,519),(3312,549),(3428,569),(3484,576),(3520,582),(3632,598),(3766,617),(3920,640),(4070,666),(4254,692),(4442,723),(4492,728)]
def c770tree : CapTree := (.slab .leaf .leaf)
theorem c770 : PaidIndex 28 770 := by
  have sub : c770bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps67u1.bounds)
  exact c770tree.paid (domain := p67.wheel) (blocks := c770bounds) (fun c h => Caps67u1.sound c (sub h)) 28 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(4070,666),(4302,696),(4313,699)]
def c771tree : CapTree := .leaf
theorem c771 : PaidIndex 28 771 := by
  have sub : c771bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps67u1.bounds)
  exact c771tree.paid (domain := p67.wheel) (blocks := c771bounds) (fun c h => Caps67u1.sound c (sub h)) 28 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(4070,666),(4142,675)]
def c772tree : CapTree := .leaf
theorem c772 : PaidIndex 28 772 := by
  have sub : c772bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps67u1.bounds)
  exact c772tree.paid (domain := p67.wheel) (blocks := c772bounds) (fun c h => Caps67u1.sound c (sub h)) 28 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(2336,397),(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3108,516),(3182,532),(3278,545),(3372,561),(3504,577),(3648,600),(3812,625),(3977,652)]
def c773tree : CapTree := .leaf
theorem c773 : PaidIndex 28 773 := by
  have sub : c773bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps67u1.bounds)
  exact c773tree.paid (domain := p67.wheel) (blocks := c773bounds) (fun c h => Caps67u1.sound c (sub h)) 28 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(2256,385),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2880,482),(2982,496),(3086,513),(3180,531),(3290,548),(3410,566),(3552,587),(3716,612),(3819,626)]
def c774tree : CapTree := .leaf
theorem c774 : PaidIndex 28 774 := by
  have sub : c774bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps67u1.bounds)
  exact c774tree.paid (domain := p67.wheel) (blocks := c774bounds) (fun c h => Caps67u1.sound c (sub h)) 28 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(2296,390),(2410,408),(2528,429),(2650,450),(2802,471),(2863,480),(2882,483),(2982,496),(3086,513),(3180,531),(3290,548),(3410,566),(3552,587),(3667,604)]
def c775tree : CapTree := (.slab .leaf .leaf)
theorem c775 : PaidIndex 28 775 := by
  have sub : c775bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps67u1.bounds)
  exact c775tree.paid (domain := p67.wheel) (blocks := c775bounds) (fun c h => Caps67u1.sound c (sub h)) 28 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(2238,382),(2342,398),(2462,416),(2590,438),(2736,461),(2807,472),(2820,474),(2906,485),(2994,500),(3102,515),(3204,534),(3332,552),(3458,574),(3594,594)]
def c776tree : CapTree := (.slab .leaf .leaf)
theorem c776 : PaidIndex 28 776 := by
  have sub : c776bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps67u1.bounds)
  exact c776tree.paid (domain := p67.wheel) (blocks := c776bounds) (fun c h => Caps67u1.sound c (sub h)) 28 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(2154,370),(2256,385),(2380,404),(2502,426),(2644,448),(2712,458),(2752,465),(2798,470),(2906,485),(3010,503),(3131,520),(3260,542),(3400,565),(3521,583)]
def c777tree : CapTree := (.slab .leaf .leaf)
theorem c777 : PaidIndex 28 777 := by
  have sub : c777bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps67u1.bounds)
  exact c777tree.paid (domain := p67.wheel) (blocks := c777bounds) (fun c h => Caps67u1.sound c (sub h)) 28 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(2064,358),(2160,371),(2284,388),(2440,411),(2594,439),(2614,443),(2646,449),(2690,455),(2780,468),(2892,484),(3010,503),(3150,524),(3290,548),(3381,563)]
def c778tree : CapTree := (.slab .leaf .leaf)
theorem c778 : PaidIndex 28 778 := by
  have sub : c778bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps67u1.bounds)
  exact c778tree.paid (domain := p67.wheel) (blocks := c778bounds) (fun c h => Caps67u1.sound c (sub h)) 28 778 (by decide +kernel)
def c779bounds : List (ℕ × ℕ) := [(1936,336),(1956,339),(1966,342),(1982,344),(1994,347),(2004,349),(2016,351),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2226,381),(2296,390),(2370,402),(2456,415),(2532,430),(2614,443),(2712,458),(2826,475),(2972,495),(3131,520),(3247,542)]
def c779tree : CapTree := .leaf
theorem c779 : PaidIndex 28 779 := by
  have sub : c779bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps67u1.bounds)
  exact c779tree.paid (domain := p67.wheel) (blocks := c779bounds) (fun c h => Caps67u1.sound c (sub h)) 28 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(1922,334),(2000,348),(2100,362),(2220,380),(2370,402),(2444,412),(2446,413),(2526,428),(2604,442),(2694,456),(2808,472),(2948,492),(3108,516),(3118,519)]
def c780tree : CapTree := (.slab .leaf .leaf)
theorem c780 : PaidIndex 28 780 := by
  have sub : c780bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps67u1.bounds)
  exact c780tree.paid (domain := p67.wheel) (blocks := c780bounds) (fun c h => Caps67u1.sound c (sub h)) 28 780 (by decide +kernel)
def c781bounds : List (ℕ × ℕ) := [(1832,322),(1896,331),(1970,343),(2050,356),(2160,371),(2310,391),(2330,396),(2352,399),(2410,408),(2484,422),(2568,435),(2650,450),(2750,464),(2880,482),(2994,500)]
def c781tree : CapTree := (.slab .leaf .leaf)
theorem c781 : PaidIndex 28 781 := by
  have sub : c781bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps67u1.bounds)
  exact c781tree.paid (domain := p67.wheel) (blocks := c781bounds) (fun c h => Caps67u1.sound c (sub h)) 28 781 (by decide +kernel)
def c782bounds : List (ℕ × ℕ) := [(1772,310),(1830,321),(1898,332),(1982,344),(2072,359),(2190,376),(2238,382),(2262,387),(2318,393),(2406,407),(2484,422),(2582,436),(2680,453),(2802,471),(2875,482)]
def c782tree : CapTree := (.slab .leaf .leaf)
theorem c782 : PaidIndex 28 782 := by
  have sub : c782bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps67u1.bounds)
  exact c782tree.paid (domain := p67.wheel) (blocks := c782bounds) (fun c h => Caps67u1.sound c (sub h)) 28 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(1706,299),(1772,310),(1832,322),(1902,333),(1992,346),(2100,362),(2136,368),(2175,374),(2190,376),(2256,385),(2336,397),(2440,411),(2528,429),(2630,445),(2746,463),(2761,465)]
def c783tree : CapTree := (.slab .leaf .leaf)
theorem c783 : PaidIndex 28 783 := by
  have sub : c783bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps67u1.bounds)
  exact c783tree.paid (domain := p67.wheel) (blocks := c783bounds) (fun c h => Caps67u1.sound c (sub h)) 28 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(1652,290),(1730,302),(1812,316),(1896,331),(1992,346),(2036,355),(2076,360),(2091,362),(2132,367),(2194,377),(2284,388),(2380,404),(2483,420),(2594,439),(2651,451)]
def c784tree : CapTree := (.slab .leaf .leaf)
theorem c784 : PaidIndex 28 784 := by
  have sub : c784bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps67u1.bounds)
  exact c784tree.paid (domain := p67.wheel) (blocks := c784bounds) (fun c h => Caps67u1.sound c (sub h)) 28 784 (by decide +kernel)
def c785bounds : List (ℕ × ℕ) := [(1580,280),(1650,289),(1730,302),(1816,317),(1898,332),(1966,342),(1994,347),(2000,348),(2010,350),(2034,354),(2076,360),(2136,368),(2198,378),(2288,389),(2386,405),(2490,423),(2545,432)]
def c785tree : CapTree := (.slab .leaf .leaf)
theorem c785 : PaidIndex 28 785 := by
  have sub : c785bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps67u1.bounds)
  exact c785tree.paid (domain := p67.wheel) (blocks := c785bounds) (fun c h => Caps67u1.sound c (sub h)) 28 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(1502,263),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2050,356),(2126,366),(2220,380),(2336,397),(2444,412)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 28 786 := by
  have sub : c786bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps67u1.bounds)
  exact c786tree.paid (domain := p67.wheel) (blocks := c786bounds) (fun c h => Caps67u1.sound c (sub h)) 28 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2256,385),(2347,399)]
def c787tree : CapTree := .leaf
theorem c787 : PaidIndex 28 787 := by
  have sub : c787bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps67u1.bounds)
  exact c787tree.paid (domain := p67.wheel) (blocks := c787bounds) (fun c h => Caps67u1.sound c (sub h)) 28 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(1398,244),(1436,250),(1476,257),(1512,264),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2254,385)]
def c788tree : CapTree := .leaf
theorem c788 : PaidIndex 28 788 := by
  have sub : c788bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps67u1.bounds)
  exact c788tree.paid (domain := p67.wheel) (blocks := c788bounds) (fun c h => Caps67u1.sound c (sub h)) 28 788 (by decide +kernel)
def c789bounds : List (ℕ × ℕ) := [(1346,235),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2064,358),(2154,370),(2164,372)]
def c789tree : CapTree := .leaf
theorem c789 : PaidIndex 28 789 := by
  have sub : c789bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps67u1.bounds)
  exact c789tree.paid (domain := p67.wheel) (blocks := c789bounds) (fun c h => Caps67u1.sound c (sub h)) 28 789 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨766, c766⟩,⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩,⟨779, c779⟩,⟨780, c780⟩,⟨781, c781⟩,⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩,⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩,⟨789, c789⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow28Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow28Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c790bounds : List (ℕ × ℕ) := [(1286,226),(1320,230),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2064,358),(2078,361)]
def c790tree : CapTree := .leaf
theorem c790 : PaidIndex 28 790 := by
  have sub : c790bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps67u1.bounds)
  exact c790tree.paid (domain := p67.wheel) (blocks := c790bounds) (fun c h => Caps67u1.sound c (sub h)) 28 790 (by decide +kernel)
def c791bounds : List (ℕ × ℕ) := [(1268,223),(1304,228),(1344,234),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1562,276),(1580,280),(1606,284),(1636,288),(1682,294),(1730,302),(1776,311),(1824,319),(1882,328),(1944,338),(1995,348)]
def c791tree : CapTree := .leaf
theorem c791 : PaidIndex 28 791 := by
  have sub : c791bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps67u1.bounds)
  exact c791tree.paid (domain := p67.wheel) (blocks := c791bounds) (fun c h => Caps67u1.sound c (sub h)) 28 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(1248,219),(1278,224),(1320,230),(1362,237),(1404,245),(1448,252),(1490,260),(1535,267),(1562,276),(1584,281),(1610,285),(1650,289),(1696,297),(1750,305),(1806,315),(1866,325),(1932,335),(1955,339)]
def c792tree : CapTree := .leaf
theorem c792 : PaidIndex 28 792 := by
  have sub : c792bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps67u1.bounds)
  exact c792tree.paid (domain := p67.wheel) (blocks := c792bounds) (fun c h => Caps67u1.sound c (sub h)) 28 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(1200,211),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1488,259),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1756,306),(1812,316),(1872,326),(1916,334)]
def c793tree : CapTree := .leaf
theorem c793 : PaidIndex 28 793 := by
  have sub : c793bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps67u1.bounds)
  exact c793tree.paid (domain := p67.wheel) (blocks := c793bounds) (fun c h => Caps67u1.sound c (sub h)) 28 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(1152,204),(1186,208),(1218,214),(1254,220),(1286,226),(1332,232),(1376,241),(1430,249),(1482,258),(1535,267),(1566,277),(1602,283),(1650,289),(1700,298),(1760,307),(1820,318),(1840,323)]
def c794tree : CapTree := .leaf
theorem c794 : PaidIndex 28 794 := by
  have sub : c794bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps67u1.bounds)
  exact c794tree.paid (domain := p67.wheel) (blocks := c794bounds) (fun c h => Caps67u1.sound c (sub h)) 28 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(1110,196),(1134,201),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1652,290),(1706,299),(1767,309)]
def c795tree : CapTree := .leaf
theorem c795 : PaidIndex 28 795 := by
  have sub : c795bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps67u1.bounds)
  exact c795tree.paid (domain := p67.wheel) (blocks := c795bounds) (fun c h => Caps67u1.sound c (sub h)) 28 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(1068,189),(1092,193),(1122,198),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1362,237),(1412,247),(1470,256),(1530,266),(1566,277),(1606,284),(1662,291),(1697,298)]
def c796tree : CapTree := .leaf
theorem c796 : PaidIndex 28 796 := by
  have sub : c796bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps67u1.bounds)
  exact c796tree.paid (domain := p67.wheel) (blocks := c796bounds) (fun c h => Caps67u1.sound c (sub h)) 28 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(1022,183),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1535,267),(1572,279),(1622,286),(1629,287)]
def c797tree : CapTree := .leaf
theorem c797 : PaidIndex 28 797 := by
  have sub : c797bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps67u1.bounds)
  exact c797tree.paid (domain := p67.wheel) (blocks := c797bounds) (fun c h => Caps67u1.sound c (sub h)) 28 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(990,176),(1010,180),(1022,183),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1535,267),(1564,277)]
def c798tree : CapTree := .leaf
theorem c798 : PaidIndex 28 798 := by
  have sub : c798bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps67u1.bounds)
  exact c798tree.paid (domain := p67.wheel) (blocks := c798bounds) (fun c h => Caps67u1.sound c (sub h)) 28 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(952,170),(968,173),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1232,217),(1284,225),(1344,234),(1404,245),(1470,256),(1502,263)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 28 799 := by
  have sub : c799bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps67u1.bounds)
  exact c799tree.paid (domain := p67.wheel) (blocks := c799bounds) (fun c h => Caps67u1.sound c (sub h)) 28 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1346,235),(1410,246),(1442,251)]
def c800tree : CapTree := .leaf
theorem c800 : PaidIndex 28 800 := by
  have sub : c800bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps67u1.bounds)
  exact c800tree.paid (domain := p67.wheel) (blocks := c800bounds) (fun c h => Caps67u1.sound c (sub h)) 28 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1124,199),(1172,206),(1220,215),(1278,224),(1344,234),(1385,242)]
def c801tree : CapTree := .leaf
theorem c801 : PaidIndex 28 801 := by
  have sub : c801bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps67u1.bounds)
  exact c801tree.paid (domain := p67.wheel) (blocks := c801bounds) (fun c h => Caps67u1.sound c (sub h)) 28 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(842,153),(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1186,208),(1238,218),(1304,228),(1330,232)]
def c802tree : CapTree := .leaf
theorem c802 : PaidIndex 28 802 := by
  have sub : c802bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps67u1.bounds)
  exact c802tree.paid (domain := p67.wheel) (blocks := c802bounds) (fun c h => Caps67u1.sound c (sub h)) 28 802 (by decide +kernel)
def c803bounds : List (ℕ × ℕ) := [(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1230,216),(1277,224)]
def c803tree : CapTree := .leaf
theorem c803 : PaidIndex 28 803 := by
  have sub : c803bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps67u1.bounds)
  exact c803tree.paid (domain := p67.wheel) (blocks := c803bounds) (fun c h => Caps67u1.sound c (sub h)) 28 803 (by decide +kernel)
def c804bounds : List (ℕ × ℕ) := [(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1226,216)]
def c804tree : CapTree := .leaf
theorem c804 : PaidIndex 28 804 := by
  have sub : c804bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c804bounds.Sublist Caps67u1.bounds)
  exact c804tree.paid (domain := p67.wheel) (blocks := c804bounds) (fun c h => Caps67u1.sound c (sub h)) 28 804 (by decide +kernel)
def c805bounds : List (ℕ × ℕ) := [(750,137),(762,139),(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1178,207)]
def c805tree : CapTree := .leaf
theorem c805 : PaidIndex 28 805 := by
  have sub : c805bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c805bounds.Sublist Caps67u1.bounds)
  exact c805tree.paid (domain := p67.wheel) (blocks := c805bounds) (fun c h => Caps67u1.sound c (sub h)) 28 805 (by decide +kernel)
def c806bounds : List (ℕ × ℕ) := [(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1131,201)]
def c806tree : CapTree := .leaf
theorem c806 : PaidIndex 28 806 := by
  have sub : c806bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c806bounds.Sublist Caps67u1.bounds)
  exact c806tree.paid (domain := p67.wheel) (blocks := c806bounds) (fun c h => Caps67u1.sound c (sub h)) 28 806 (by decide +kernel)
def c807bounds : List (ℕ × ℕ) := [(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1086,193)]
def c807tree : CapTree := .leaf
theorem c807 : PaidIndex 28 807 := by
  have sub : c807bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c807bounds.Sublist Caps67u1.bounds)
  exact c807tree.paid (domain := p67.wheel) (blocks := c807bounds) (fun c h => Caps67u1.sound c (sub h)) 28 807 (by decide +kernel)
def c808bounds : List (ℕ × ℕ) := [(692,128),(702,129),(708,130),(714,131),(726,133),(738,135),(750,137),(762,139),(776,142),(792,144),(810,147),(818,150),(838,152),(860,156),(886,160),(912,165),(952,170),(994,177),(1036,185),(1064,189)]
def c808tree : CapTree := .leaf
theorem c808 : PaidIndex 28 808 := by
  have sub : c808bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c808bounds.Sublist Caps67u1.bounds)
  exact c808tree.paid (domain := p67.wheel) (blocks := c808bounds) (fun c h => Caps67u1.sound c (sub h)) 28 808 (by decide +kernel)
def c809bounds : List (ℕ × ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(828,151),(848,154),(872,158),(902,163),(936,168),(980,175),(1022,183),(1043,186)]
def c809tree : CapTree := .leaf
theorem c809 : PaidIndex 28 809 := by
  have sub : c809bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c809bounds.Sublist Caps67u1.bounds)
  exact c809tree.paid (domain := p67.wheel) (blocks := c809bounds) (fun c h => Caps67u1.sound c (sub h)) 28 809 (by decide +kernel)
def c810bounds : List (ℕ × ℕ) := [(648,119),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(976,174),(1001,179)]
def c810tree : CapTree := .leaf
theorem c810 : PaidIndex 28 810 := by
  have sub : c810bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c810bounds.Sublist Caps67u1.bounds)
  exact c810tree.paid (domain := p67.wheel) (blocks := c810bounds) (fun c h => Caps67u1.sound c (sub h)) 28 810 (by decide +kernel)
def c811bounds : List (ℕ × ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(962,172)]
def c811tree : CapTree := .leaf
theorem c811 : PaidIndex 28 811 := by
  have sub : c811bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c811bounds.Sublist Caps67u1.bounds)
  exact c811tree.paid (domain := p67.wheel) (blocks := c811bounds) (fun c h => Caps67u1.sound c (sub h)) 28 811 (by decide +kernel)
def c812bounds : List (ℕ × ℕ) := [(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(872,158),(908,164),(923,166)]
def c812tree : CapTree := .leaf
theorem c812 : PaidIndex 28 812 := by
  have sub : c812bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c812bounds.Sublist Caps67u1.bounds)
  exact c812tree.paid (domain := p67.wheel) (blocks := c812bounds) (fun c h => Caps67u1.sound c (sub h)) 28 812 (by decide +kernel)
def c813bounds : List (ℕ × ℕ) := [(576,108),(586,109),(596,111),(608,113),(620,115),(634,117),(650,120),(662,123),(678,125),(692,128),(714,131),(738,135),(768,140),(800,145),(828,151),(866,157),(887,161)]
def c813tree : CapTree := .leaf
theorem c813 : PaidIndex 28 813 := by
  have sub : c813bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c813bounds.Sublist Caps67u1.bounds)
  exact c813tree.paid (domain := p67.wheel) (blocks := c813bounds) (fun c h => Caps67u1.sound c (sub h)) 28 813 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨790, c790⟩,⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩,⟨803, c803⟩,⟨804, c804⟩,⟨805, c805⟩,⟨806, c806⟩,⟨807, c807⟩,⟨808, c808⟩,⟨809, c809⟩,⟨810, c810⟩,⟨811, c811⟩,⟨812, c812⟩,⟨813, c813⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow28Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow28Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c814bounds : List (ℕ × ℕ) := [(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(818,150),(851,155)]
def c814tree : CapTree := .leaf
theorem c814 : PaidIndex 28 814 := by
  have sub : c814bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c814bounds.Sublist Caps67u1.bounds)
  exact c814tree.paid (domain := p67.wheel) (blocks := c814bounds) (fun c h => Caps67u1.sound c (sub h)) 28 814 (by decide +kernel)
def c815bounds : List (ℕ × ℕ) := [(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(818,150)]
def c815tree : CapTree := .leaf
theorem c815 : PaidIndex 28 815 := by
  have sub : c815bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c815bounds.Sublist Caps67u1.bounds)
  exact c815tree.paid (domain := p67.wheel) (blocks := c815bounds) (fun c h => Caps67u1.sound c (sub h)) 28 815 (by decide +kernel)
def c816bounds : List (ℕ × ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(785,143)]
def c816tree : CapTree := .leaf
theorem c816 : PaidIndex 28 816 := by
  have sub : c816bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c816bounds.Sublist Caps67u1.bounds)
  exact c816tree.paid (domain := p67.wheel) (blocks := c816bounds) (fun c h => Caps67u1.sound c (sub h)) 28 816 (by decide +kernel)
def c817bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(754,138)]
def c817tree : CapTree := .leaf
theorem c817 : PaidIndex 28 817 := by
  have sub : c817bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c817bounds.Sublist Caps67u1.bounds)
  exact c817tree.paid (domain := p67.wheel) (blocks := c817bounds) (fun c h => Caps67u1.sound c (sub h)) 28 817 (by decide +kernel)
def c818bounds : List (ℕ × ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(686,127),(720,132),(724,133)]
def c818tree : CapTree := .leaf
theorem c818 : PaidIndex 28 818 := by
  have sub : c818bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c818bounds.Sublist Caps67u1.bounds)
  exact c818tree.paid (domain := p67.wheel) (blocks := c818bounds) (fun c h => Caps67u1.sound c (sub h)) 28 818 (by decide +kernel)
def c819bounds : List (ℕ × ℕ) := [(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(586,109),(608,113),(642,118),(672,124),(695,129)]
def c819tree : CapTree := .leaf
theorem c819 : PaidIndex 28 819 := by
  have sub : c819bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c819bounds.Sublist Caps67u1.bounds)
  exact c819tree.paid (domain := p67.wheel) (blocks := c819bounds) (fun c h => Caps67u1.sound c (sub h)) 28 819 (by decide +kernel)
def c820bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(650,120),(668,124)]
def c820tree : CapTree := .leaf
theorem c820 : PaidIndex 28 820 := by
  have sub : c820bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c820bounds.Sublist Caps67u1.bounds)
  exact c820tree.paid (domain := p67.wheel) (blocks := c820bounds) (fun c h => Caps67u1.sound c (sub h)) 28 820 (by decide +kernel)
def c821bounds : List (ℕ × ℕ) := [(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(641,118)]
def c821tree : CapTree := .leaf
theorem c821 : PaidIndex 28 821 := by
  have sub : c821bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c821bounds.Sublist Caps67u1.bounds)
  exact c821tree.paid (domain := p67.wheel) (blocks := c821bounds) (fun c h => Caps67u1.sound c (sub h)) 28 821 (by decide +kernel)
def c822bounds : List (ℕ × ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(616,115)]
def c822tree : CapTree := .leaf
theorem c822 : PaidIndex 28 822 := by
  have sub : c822bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c822bounds.Sublist Caps67u1.bounds)
  exact c822tree.paid (domain := p67.wheel) (blocks := c822bounds) (fun c h => Caps67u1.sound c (sub h)) 28 822 (by decide +kernel)
def c823bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(591,110)]
def c823tree : CapTree := .leaf
theorem c823 : PaidIndex 28 823 := by
  have sub : c823bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c823bounds.Sublist Caps67u1.bounds)
  exact c823tree.paid (domain := p67.wheel) (blocks := c823bounds) (fun c h => Caps67u1.sound c (sub h)) 28 823 (by decide +kernel)
def c824bounds : List (ℕ × ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(579,109)]
def c824tree : CapTree := .leaf
theorem c824 : PaidIndex 28 824 := by
  have sub : c824bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c824bounds.Sublist Caps67u1.bounds)
  exact c824tree.paid (domain := p67.wheel) (blocks := c824bounds) (fun c h => Caps67u1.sound c (sub h)) 28 824 (by decide +kernel)
def c825bounds : List (ℕ × ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(568,108)]
def c825tree : CapTree := .leaf
theorem c825 : PaidIndex 28 825 := by
  have sub : c825bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c825bounds.Sublist Caps67u1.bounds)
  exact c825tree.paid (domain := p67.wheel) (blocks := c825bounds) (fun c h => Caps67u1.sound c (sub h)) 28 825 (by decide +kernel)
def c826bounds : List (ℕ × ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(545,102)]
def c826tree : CapTree := .leaf
theorem c826 : PaidIndex 28 826 := by
  have sub : c826bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c826bounds.Sublist Caps67u1.bounds)
  exact c826tree.paid (domain := p67.wheel) (blocks := c826bounds) (fun c h => Caps67u1.sound c (sub h)) 28 826 (by decide +kernel)
def c827bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(523,99)]
def c827tree : CapTree := .leaf
theorem c827 : PaidIndex 28 827 := by
  have sub : c827bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c827bounds.Sublist Caps67u1.bounds)
  exact c827tree.paid (domain := p67.wheel) (blocks := c827bounds) (fun c h => Caps67u1.sound c (sub h)) 28 827 (by decide +kernel)
def c828bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(503,94)]
def c828tree : CapTree := .leaf
theorem c828 : PaidIndex 28 828 := by
  have sub : c828bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c828bounds.Sublist Caps67u1.bounds)
  exact c828tree.paid (domain := p67.wheel) (blocks := c828bounds) (fun c h => Caps67u1.sound c (sub h)) 28 828 (by decide +kernel)
def c829bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(410,78),(422,80),(438,83),(450,86),(462,88),(480,91),(483,93)]
def c829tree : CapTree := .leaf
theorem c829 : PaidIndex 28 829 := by
  have sub : c829bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c829bounds.Sublist Caps67u1.bounds)
  exact c829tree.paid (domain := p67.wheel) (blocks := c829bounds) (fun c h => Caps67u1.sound c (sub h)) 28 829 (by decide +kernel)
def c830bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(410,78),(432,82),(450,86),(463,89)]
def c830tree : CapTree := .leaf
theorem c830 : PaidIndex 28 830 := by
  have sub : c830bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c830bounds.Sublist Caps67u1.bounds)
  exact c830tree.paid (domain := p67.wheel) (blocks := c830bounds) (fun c h => Caps67u1.sound c (sub h)) 28 830 (by decide +kernel)
def c831bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(420,79),(440,84),(445,85)]
def c831tree : CapTree := .leaf
theorem c831 : PaidIndex 28 831 := by
  have sub : c831bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c831bounds.Sublist Caps67u1.bounds)
  exact c831tree.paid (domain := p67.wheel) (blocks := c831bounds) (fun c h => Caps67u1.sound c (sub h)) 28 831 (by decide +kernel)
def c832bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(362,69),(378,72),(396,76),(420,79),(427,82)]
def c832tree : CapTree := .leaf
theorem c832 : PaidIndex 28 832 := by
  have sub : c832bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c832bounds.Sublist Caps67u1.bounds)
  exact c832tree.paid (domain := p67.wheel) (blocks := c832bounds) (fun c h => Caps67u1.sound c (sub h)) 28 832 (by decide +kernel)
def c833bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70),(392,75),(410,78)]
def c833tree : CapTree := .leaf
theorem c833 : PaidIndex 28 833 := by
  have sub : c833bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c833bounds.Sublist Caps67u1.bounds)
  exact c833tree.paid (domain := p67.wheel) (blocks := c833bounds) (fun c h => Caps67u1.sound c (sub h)) 28 833 (by decide +kernel)
def c834bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(394,76)]
def c834tree : CapTree := .leaf
theorem c834 : PaidIndex 28 834 := by
  have sub : c834bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c834bounds.Sublist Caps67u1.bounds)
  exact c834tree.paid (domain := p67.wheel) (blocks := c834bounds) (fun c h => Caps67u1.sound c (sub h)) 28 834 (by decide +kernel)
def c835bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(378,72)]
def c835tree : CapTree := .leaf
theorem c835 : PaidIndex 28 835 := by
  have sub : c835bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c835bounds.Sublist Caps67u1.bounds)
  exact c835tree.paid (domain := p67.wheel) (blocks := c835bounds) (fun c h => Caps67u1.sound c (sub h)) 28 835 (by decide +kernel)
def c836bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(362,69),(363,70)]
def c836tree : CapTree := .leaf
theorem c836 : PaidIndex 28 836 := by
  have sub : c836bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c836bounds.Sublist Caps67u1.bounds)
  exact c836tree.paid (domain := p67.wheel) (blocks := c836bounds) (fun c h => Caps67u1.sound c (sub h)) 28 836 (by decide +kernel)
def c837bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(349,67)]
def c837tree : CapTree := .leaf
theorem c837 : PaidIndex 28 837 := by
  have sub : c837bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c837bounds.Sublist Caps67u1.bounds)
  exact c837tree.paid (domain := p67.wheel) (blocks := c837bounds) (fun c h => Caps67u1.sound c (sub h)) 28 837 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨814, c814⟩,⟨815, c815⟩,⟨816, c816⟩,⟨817, c817⟩,⟨818, c818⟩,⟨819, c819⟩,⟨820, c820⟩,⟨821, c821⟩,⟨822, c822⟩,⟨823, c823⟩,⟨824, c824⟩,⟨825, c825⟩,⟨826, c826⟩,⟨827, c827⟩,⟨828, c828⟩,⟨829, c829⟩,⟨830, c830⟩,⟨831, c831⟩,⟨832, c832⟩,⟨833, c833⟩,⟨834, c834⟩,⟨835, c835⟩,⟨836, c836⟩,⟨837, c837⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow28Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow28Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c838bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(310,61),(330,64),(335,65)]
def c838tree : CapTree := .leaf
theorem c838 : PaidIndex 28 838 := by
  have sub : c838bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c838bounds.Sublist Caps67u1.bounds)
  exact c838tree.paid (domain := p67.wheel) (blocks := c838bounds) (fun c h => Caps67u1.sound c (sub h)) 28 838 (by decide +kernel)
def c839bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(310,61),(322,63)]
def c839tree : CapTree := .leaf
theorem c839 : PaidIndex 28 839 := by
  have sub : c839bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c839bounds.Sublist Caps67u1.bounds)
  exact c839tree.paid (domain := p67.wheel) (blocks := c839bounds) (fun c h => Caps67u1.sound c (sub h)) 28 839 (by decide +kernel)
def c840bounds : List (ℕ × ℕ) := [(230,47),(242,49),(252,51),(266,53),(278,56),(300,59),(315,62)]
def c840tree : CapTree := .leaf
theorem c840 : PaidIndex 28 840 := by
  have sub : c840bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c840bounds.Sublist Caps67u1.bounds)
  exact c840tree.paid (domain := p67.wheel) (blocks := c840bounds) (fun c h => Caps67u1.sound c (sub h)) 28 840 (by decide +kernel)
def c841bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(300,59),(309,61)]
def c841tree : CapTree := .leaf
theorem c841 : PaidIndex 28 841 := by
  have sub : c841bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c841bounds.Sublist Caps67u1.bounds)
  exact c841tree.paid (domain := p67.wheel) (blocks := c841bounds) (fun c h => Caps67u1.sound c (sub h)) 28 841 (by decide +kernel)
def c842bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(297,59)]
def c842tree : CapTree := .leaf
theorem c842 : PaidIndex 28 842 := by
  have sub : c842bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c842bounds.Sublist Caps67u1.bounds)
  exact c842tree.paid (domain := p67.wheel) (blocks := c842bounds) (fun c h => Caps67u1.sound c (sub h)) 28 842 (by decide +kernel)
def c843bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(285,57)]
def c843tree : CapTree := .leaf
theorem c843 : PaidIndex 28 843 := by
  have sub : c843bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c843bounds.Sublist Caps67u1.bounds)
  exact c843tree.paid (domain := p67.wheel) (blocks := c843bounds) (fun c h => Caps67u1.sound c (sub h)) 28 843 (by decide +kernel)
def c844bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(274,56)]
def c844tree : CapTree := .leaf
theorem c844 : PaidIndex 28 844 := by
  have sub : c844bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c844bounds.Sublist Caps67u1.bounds)
  exact c844tree.paid (domain := p67.wheel) (blocks := c844bounds) (fun c h => Caps67u1.sound c (sub h)) 28 844 (by decide +kernel)
def c845bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(263,53)]
def c845tree : CapTree := .leaf
theorem c845 : PaidIndex 28 845 := by
  have sub : c845bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c845bounds.Sublist Caps67u1.bounds)
  exact c845tree.paid (domain := p67.wheel) (blocks := c845bounds) (fun c h => Caps67u1.sound c (sub h)) 28 845 (by decide +kernel)
def c846bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(252,51)]
def c846tree : CapTree := .leaf
theorem c846 : PaidIndex 28 846 := by
  have sub : c846bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c846bounds.Sublist Caps67u1.bounds)
  exact c846tree.paid (domain := p67.wheel) (blocks := c846bounds) (fun c h => Caps67u1.sound c (sub h)) 28 846 (by decide +kernel)
def c847bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(218,46),(230,47),(242,49)]
def c847tree : CapTree := .leaf
theorem c847 : PaidIndex 28 847 := by
  have sub : c847bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c847bounds.Sublist Caps67u1.bounds)
  exact c847tree.paid (domain := p67.wheel) (blocks := c847bounds) (fun c h => Caps67u1.sound c (sub h)) 28 847 (by decide +kernel)
def c848bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(233,48)]
def c848tree : CapTree := .leaf
theorem c848 : PaidIndex 28 848 := by
  have sub : c848bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c848bounds.Sublist Caps67u1.bounds)
  exact c848tree.paid (domain := p67.wheel) (blocks := c848bounds) (fun c h => Caps67u1.sound c (sub h)) 28 848 (by decide +kernel)
def c849bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(218,46),(224,47)]
def c849tree : CapTree := .leaf
theorem c849 : PaidIndex 28 849 := by
  have sub : c849bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c849bounds.Sublist Caps67u1.bounds)
  exact c849tree.paid (domain := p67.wheel) (blocks := c849bounds) (fun c h => Caps67u1.sound c (sub h)) 28 849 (by decide +kernel)
def c850bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(215,45)]
def c850tree : CapTree := .leaf
theorem c850 : PaidIndex 28 850 := by
  have sub : c850bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c850bounds.Sublist Caps67u1.bounds)
  exact c850tree.paid (domain := p67.wheel) (blocks := c850bounds) (fun c h => Caps67u1.sound c (sub h)) 28 850 (by decide +kernel)
def c851bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(206,43)]
def c851tree : CapTree := .leaf
theorem c851 : PaidIndex 28 851 := by
  have sub : c851bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c851bounds.Sublist Caps67u1.bounds)
  exact c851tree.paid (domain := p67.wheel) (blocks := c851bounds) (fun c h => Caps67u1.sound c (sub h)) 28 851 (by decide +kernel)
def c852bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(198,42)]
def c852tree : CapTree := .leaf
theorem c852 : PaidIndex 28 852 := by
  have sub : c852bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c852bounds.Sublist Caps67u1.bounds)
  exact c852tree.paid (domain := p67.wheel) (blocks := c852bounds) (fun c h => Caps67u1.sound c (sub h)) 28 852 (by decide +kernel)
def c853bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(190,41)]
def c853tree : CapTree := .leaf
theorem c853 : PaidIndex 28 853 := by
  have sub : c853bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c853bounds.Sublist Caps67u1.bounds)
  exact c853tree.paid (domain := p67.wheel) (blocks := c853bounds) (fun c h => Caps67u1.sound c (sub h)) 28 853 (by decide +kernel)
def c854bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(183,39)]
def c854tree : CapTree := .leaf
theorem c854 : PaidIndex 28 854 := by
  have sub : c854bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c854bounds.Sublist Caps67u1.bounds)
  exact c854tree.paid (domain := p67.wheel) (blocks := c854bounds) (fun c h => Caps67u1.sound c (sub h)) 28 854 (by decide +kernel)
def c855bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(175,37)]
def c855tree : CapTree := .leaf
theorem c855 : PaidIndex 28 855 := by
  have sub : c855bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c855bounds.Sublist Caps67u1.bounds)
  exact c855tree.paid (domain := p67.wheel) (blocks := c855bounds) (fun c h => Caps67u1.sound c (sub h)) 28 855 (by decide +kernel)
def c856bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(172,37)]
def c856tree : CapTree := .leaf
theorem c856 : PaidIndex 28 856 := by
  have sub : c856bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c856bounds.Sublist Caps67u1.bounds)
  exact c856tree.paid (domain := p67.wheel) (blocks := c856bounds) (fun c h => Caps67u1.sound c (sub h)) 28 856 (by decide +kernel)
def c857bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(158,34),(162,35),(168,36)]
def c857tree : CapTree := .leaf
theorem c857 : PaidIndex 28 857 := by
  have sub : c857bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c857bounds.Sublist Caps67u1.bounds)
  exact c857tree.paid (domain := p67.wheel) (blocks := c857bounds) (fun c h => Caps67u1.sound c (sub h)) 28 857 (by decide +kernel)
def c858bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(158,34),(162,35)]
def c858tree : CapTree := .leaf
theorem c858 : PaidIndex 28 858 := by
  have sub : c858bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c858bounds.Sublist Caps67u1.bounds)
  exact c858tree.paid (domain := p67.wheel) (blocks := c858bounds) (fun c h => Caps67u1.sound c (sub h)) 28 858 (by decide +kernel)
def c859bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(155,33)]
def c859tree : CapTree := .leaf
theorem c859 : PaidIndex 28 859 := by
  have sub : c859bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c859bounds.Sublist Caps67u1.bounds)
  exact c859tree.paid (domain := p67.wheel) (blocks := c859bounds) (fun c h => Caps67u1.sound c (sub h)) 28 859 (by decide +kernel)
def c860bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(149,32)]
def c860tree : CapTree := .leaf
theorem c860 : PaidIndex 28 860 := by
  have sub : c860bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c860bounds.Sublist Caps67u1.bounds)
  exact c860tree.paid (domain := p67.wheel) (blocks := c860bounds) (fun c h => Caps67u1.sound c (sub h)) 28 860 (by decide +kernel)
def c861bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(136,29),(143,31)]
def c861tree : CapTree := .leaf
theorem c861 : PaidIndex 28 861 := by
  have sub : c861bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c861bounds.Sublist Caps67u1.bounds)
  exact c861tree.paid (domain := p67.wheel) (blocks := c861bounds) (fun c h => Caps67u1.sound c (sub h)) 28 861 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨838, c838⟩,⟨839, c839⟩,⟨840, c840⟩,⟨841, c841⟩,⟨842, c842⟩,⟨843, c843⟩,⟨844, c844⟩,⟨845, c845⟩,⟨846, c846⟩,⟨847, c847⟩,⟨848, c848⟩,⟨849, c849⟩,⟨850, c850⟩,⟨851, c851⟩,⟨852, c852⟩,⟨853, c853⟩,⟨854, c854⟩,⟨855, c855⟩,⟨856, c856⟩,⟨857, c857⟩,⟨858, c858⟩,⟨859, c859⟩,⟨860, c860⟩,⟨861, c861⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow28Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow28Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c862bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28),(138,30)]
def c862tree : CapTree := .leaf
theorem c862 : PaidIndex 28 862 := by
  have sub : c862bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c862bounds.Sublist Caps67u1.bounds)
  exact c862tree.paid (domain := p67.wheel) (blocks := c862bounds) (fun c h => Caps67u1.sound c (sub h)) 28 862 (by decide +kernel)
def c863bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28),(132,29)]
def c863tree : CapTree := .leaf
theorem c863 : PaidIndex 28 863 := by
  have sub : c863bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c863bounds.Sublist Caps67u1.bounds)
  exact c863tree.paid (domain := p67.wheel) (blocks := c863bounds) (fun c h => Caps67u1.sound c (sub h)) 28 863 (by decide +kernel)
def c864bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(127,28)]
def c864tree : CapTree := .leaf
theorem c864 : PaidIndex 28 864 := by
  have sub : c864bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c864bounds.Sublist Caps67u1.bounds)
  exact c864tree.paid (domain := p67.wheel) (blocks := c864bounds) (fun c h => Caps67u1.sound c (sub h)) 28 864 (by decide +kernel)
def c865bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(120,26),(122,27)]
def c865tree : CapTree := .leaf
theorem c865 : PaidIndex 28 865 := by
  have sub : c865bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c865bounds.Sublist Caps67u1.bounds)
  exact c865tree.paid (domain := p67.wheel) (blocks := c865bounds) (fun c h => Caps67u1.sound c (sub h)) 28 865 (by decide +kernel)
def c866bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(117,26)]
def c866tree : CapTree := .leaf
theorem c866 : PaidIndex 28 866 := by
  have sub : c866bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c866bounds.Sublist Caps67u1.bounds)
  exact c866tree.paid (domain := p67.wheel) (blocks := c866bounds) (fun c h => Caps67u1.sound c (sub h)) 28 866 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 28 j } := [⟨862, c862⟩,⟨863, c863⟩,⟨864, c864⟩,⟨865, c865⟩,⟨866, c866⟩]
def batch : PaidBatch 28 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 5 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow28Part06

namespace LegendreP2.Proofs.H25.Wheel28
def batch : PaidBatch 28 := LayerRow28.batch |>.merge WheelTables.WheelRow28Part00.batch |>.merge WheelTables.WheelRow28Part01.batch |>.merge WheelTables.WheelRow28Part02.batch |>.merge WheelTables.WheelRow28Part03.batch |>.merge WheelTables.WheelRow28Part04.batch |>.merge WheelTables.WheelRow28Part05.batch |>.merge WheelTables.WheelRow28Part06.batch
def slots : List ℕ := [718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 935, 936, 937, 943, 944]
theorem slots_eq : slots.toFinset = batch.indices := by decide +kernel
theorem paidSlots (j : ℕ) (hj : j ∈ slots) : PaidIndex 28 j :=
  batch.paid j (by rw [← slots_eq]; exact List.mem_toFinset.mpr hj)
theorem count : batch.indices.card = 154 := by decide +kernel
#print axioms paidSlots
end LegendreP2.Proofs.H25.Wheel28
