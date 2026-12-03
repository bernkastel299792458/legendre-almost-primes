import S8.RealRows.Dyadic236Plan
import S8.SumWheel293
namespace ClosedCusp.Dyadic236.Wheel
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 380000
set_option maxHeartbeats 0
namespace B86S3
def caps : List (ℕ × ℕ) := [(4334,704),(4356,709),(4384,713),(4402,717),(4414,720),(4424,722),(4452,724),(4456,728),(4468,729),(4478,731),(4484,733),(4536,734),(4566,742),(4624,747),(4676,757),(4684,758)]
def refs : List (ℕ × ℕ) := [(2,156),(7,156),(157,624),(1,157),(4,157),(6,157),(158,624),(158,624),(0,158),(2,158),(4,158),(159,624),(3,159),(160,624),(9,160),(161,624)]
theorem paid : PrimeHeightJob r job86 (job86.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
end B86S3
namespace B87S0
def caps : List (ℕ × ℕ) := [(4106,672),(4108,674),(4120,675),(4124,676),(4130,677),(4134,678),(4164,679),(4170,679),(4172,681),(4182,684),(4186,684),(4190,685),(4196,686),(4200,687),(4218,688),(4236,688),(4238,688),(4254,693),(4258,694),(4272,697),(4288,697)]
def refs : List (ℕ × ℕ) := [(153,624),(153,624),(0,153),(1,153),(2,153),(3,153),(154,624),(154,624),(154,624),(0,154),(0,154),(1,154),(2,154),(3,154),(155,624),(155,624),(155,624),(0,155),(1,155),(156,624),(156,624)]
theorem paid : PrimeHeightJob r job87 (job87.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B87S0
namespace B87S3
def caps : List (ℕ × ℕ) := [(3632,598),(3634,600),(3636,602),(3648,603),(3652,604),(3658,605),(3662,606),(3664,607),(3694,608),(3698,608),(3700,608),(3702,610),(3704,612),(3706,613),(3710,613),(3714,613),(3716,613),(3720,614),(3724,615),(3726,615),(3728,616),(3730,616),(3732,617),(3736,617),(3740,617),(3744,617),(3748,617),(3752,617),(3756,617),(3760,617),(3764,617),(3766,617),(3768,619),(3772,622),(3774,622),(3778,622),(3782,622),(3786,623),(3790,624),(3792,624),(3794,625),(3798,626),(3802,627),(3806,627),(3810,627),(3814,627)]
def refs : List (ℕ × ℕ) := [(146,624),(146,624),(146,624),(0,146),(1,146),(2,146),(3,146),(4,146),(147,624),(147,624),(147,624),(147,624),(147,624),(0,147),(0,147),(0,147),(0,147),(1,147),(2,147),(2,147),(3,147),(3,147),(4,147),(148,624),(148,624),(148,624),(148,624),(148,624),(148,624),(148,624),(148,624),(148,624),(148,624),(0,148),(0,148),(0,148),(0,148),(1,148),(2,148),(2,148),(3,148),(4,148),(5,148),(149,624),(149,624),(149,624)]
theorem paid : PrimeHeightJob r job87 (job87.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B87S3
namespace B87S4
def caps : List (ℕ × ℕ) := [(3536,585),(3540,586),(3542,587),(3546,588),(3552,589),(3572,590),(3574,592),(3576,594),(3588,595),(3592,596),(3598,597),(3600,598),(3604,598),(3608,598),(3612,598),(3616,598),(3620,598),(3622,598),(3626,598),(3630,598),(3632,598),(3634,600),(3638,603),(3642,603),(3646,603),(3648,603),(3650,604),(3652,604),(3656,605),(3660,606),(3662,606),(3664,607),(3668,608),(3672,608),(3676,608),(3680,608),(3684,608),(3686,608),(3690,608),(3694,608),(3698,608),(3700,608),(3702,610),(3706,613),(3710,613),(3714,613),(3718,614)]
def refs : List (ℕ × ℕ) := [(2,144),(3,144),(4,144),(5,144),(6,144),(145,624),(145,624),(11,144),(0,145),(1,145),(2,145),(3,145),(146,624),(146,624),(146,624),(146,624),(146,624),(146,624),(146,624),(146,624),(146,624),(146,624),(0,146),(0,146),(0,146),(0,146),(1,146),(1,146),(2,146),(3,146),(3,146),(4,146),(5,146),(147,624),(147,624),(147,624),(147,624),(147,624),(147,624),(147,624),(147,624),(147,624),(147,624),(0,147),(0,147),(0,147),(1,147)]
theorem paid : PrimeHeightJob r job87 (job87.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B87S4
namespace B88S0
def caps : List (ℕ × ℕ) := [(3524,583),(3538,586),(3546,588),(3552,589),(3568,590),(3574,592),(3576,594),(3582,595),(3588,595),(3592,596),(3596,597),(3598,597),(3612,598),(3626,598)]
def refs : List (ℕ × ℕ) := [(0,144),(3,144),(5,144),(6,144),(145,624),(145,624),(11,144),(0,145),(0,145),(1,145),(2,145),(2,145),(146,624),(146,624)]
theorem paid : PrimeHeightJob r job88 (job88.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B88S0
namespace B88S1
def caps : List (ℕ × ℕ) := [(3344,559),(3360,561),(3370,563),(3394,564),(3396,566),(3398,568),(3410,569),(3420,571),(3424,572),(3456,573),(3510,578),(3512,580),(3520,583),(3536,585),(3542,587),(3546,588),(3550,589),(3564,590),(3574,592),(3576,594),(3578,595),(3594,597),(3598,597),(3608,598),(3624,598)]
def refs : List (ℕ × ℕ) := [(141,624),(1,141),(3,141),(142,624),(142,624),(142,624),(0,142),(2,142),(3,142),(143,624),(144,624),(144,624),(0,144),(2,144),(4,144),(5,144),(6,144),(145,624),(145,624),(11,144),(0,145),(2,145),(2,145),(146,624),(146,624)]
theorem paid : PrimeHeightJob r job88 (job88.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B88S1
namespace B88S3
def caps : List (ℕ × ℕ) := [(3106,519),(3136,522),(3156,528),(3168,531),(3186,533),(3192,536),(3196,537),(3202,538),(3236,539),(3252,544),(3270,547)]
def refs : List (ℕ × ℕ) := [(1,136),(137,624),(1,137),(4,137),(138,624),(9,137),(10,137),(0,138),(139,624),(0,139),(140,624)]
theorem paid : PrimeHeightJob r job88 (job88.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
end B88S3
namespace B88S4
def caps : List (ℕ × ℕ) := [(3034,506),(3038,510),(3050,511),(3086,513),(3087,514),(3090,517),(3106,519),(3110,520),(3135,522),(3136,522),(3152,527),(3161,529),(3162,529),(3168,531),(3172,532),(3186,533)]
def refs : List (ℕ × ℕ) := [(135,624),(9,134),(0,135),(136,624),(136,624),(136,624),(1,136),(2,136),(137,624),(137,624),(0,137),(2,137),(2,137),(4,137),(5,137),(138,624)]
theorem paid : PrimeHeightJob r job88 (job88.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B88S4
namespace B89S5
def caps : List (ℕ × ℕ) := [(2353,400),(2354,401),(2355,402),(2358,403),(2368,404),(2372,405),(2390,406),(2391,407),(2392,408),(2393,409),(2436,410),(2437,411),(2453,416),(2456,416),(2458,417),(2461,417),(2462,417),(2463,418),(2465,418),(2468,418),(2470,418),(2473,418),(2475,418),(2476,418),(2478,420),(2479,421),(2480,422),(2482,422),(2484,422),(2485,423),(2487,423),(2490,423),(2492,423),(2495,424),(2496,424),(2497,425),(2500,425),(2502,425),(2504,426),(2506,426),(2507,427),(2508,427),(2509,428),(2512,428),(2514,428),(2517,428),(2519,428),(2522,428),(2524,428),(2527,429),(2529,431)]
def refs : List (ℕ × ℕ) := [(121,624),(121,624),(121,624),(7,120),(0,121),(1,121),(122,624),(122,624),(122,624),(122,624),(123,624),(123,624),(0,123),(1,123),(2,123),(2,123),(2,123),(2,123),(3,123),(124,624),(124,624),(124,624),(124,624),(124,624),(124,624),(124,624),(7,123),(7,123),(7,123),(0,124),(0,124),(0,124),(0,124),(1,124),(1,124),(1,124),(2,124),(2,124),(3,124),(3,124),(3,124),(4,124),(4,124),(5,124),(125,624),(125,624),(125,624),(125,624),(125,624),(125,624),(125,624)]
theorem paid : PrimeHeightJob r job89 (job89.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B89S5
namespace B89S6
def caps : List (ℕ × ℕ) := [(2277,390),(2310,391),(2311,392),(2314,395),(2326,396),(2330,397),(2336,398),(2347,399),(2352,399),(2353,400),(2358,403),(2365,404),(2368,404),(2372,405),(2384,406),(2390,406),(2393,409),(2403,410)]
def refs : List (ℕ × ℕ) := [(119,624),(120,624),(120,624),(120,624),(0,120),(1,120),(2,120),(121,624),(121,624),(121,624),(7,120),(0,121),(0,121),(1,121),(122,624),(122,624),(122,624),(123,624)]
theorem paid : PrimeHeightJob r job89 (job89.block.steps[6]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B89S6
namespace B90S4
def caps : List (ℕ × ℕ) := [(1806,321),(1816,322),(1824,324),(1832,325),(1844,327),(1856,329),(1872,331),(1888,334),(1899,337),(1908,339),(1914,340),(1916,341),(1926,342),(1927,343),(1936,344),(1946,345),(1956,347),(1957,348)]
def refs : List (ℕ × ℕ) := [(46,110),(47,110),(48,110),(49,110),(43,112),(45,112),(47,112),(49,112),(50,112),(59,106),(56,108),(61,105),(62,105),(62,105),(63,105),(56,109),(67,104),(57,109)]
theorem paid : PrimeHeightJob r job90 (job90.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
end B90S4
namespace B90S5
def caps : List (ℕ × ℕ) := [(1805,321),(1806,321),(1807,322),(1809,322),(1810,322),(1812,322),(1814,322),(1815,322),(1817,323),(1819,323),(1821,323),(1822,323),(1824,324),(1826,325),(1827,325),(1829,325),(1831,325),(1832,325),(1833,326),(1834,326),(1836,326),(1838,327),(1840,327),(1841,327),(1843,327),(1844,327),(1845,328),(1846,328),(1848,328),(1850,328),(1852,329),(1853,329),(1855,329),(1856,329),(1857,330),(1859,330)]
def refs : List (ℕ × ℕ) := [(46,110),(46,110),(39,112),(39,112),(39,112),(39,112),(39,112),(47,110),(40,112),(40,112),(40,112),(40,112),(48,110),(41,112),(41,112),(41,112),(49,110),(49,110),(42,112),(42,112),(42,112),(43,112),(43,112),(43,112),(43,112),(43,112),(43,112),(44,112),(44,112),(44,112),(45,112),(45,112),(45,112),(45,112),(45,112),(46,112)]
theorem paid : PrimeHeightJob r job90 (job90.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B90S5
namespace B91S0
def caps : List (ℕ × ℕ) := [(1724,306),(1725,307),(1734,308),(1738,309),(1742,310),(1748,311),(1756,312),(1766,313),(1767,314),(1772,315),(1778,316),(1788,317),(1792,318),(1796,319),(1804,320),(1805,321),(1806,321),(1812,322),(1816,322),(1819,323),(1822,323),(1824,324),(1826,325),(1832,325),(1833,326),(1836,326),(1840,327),(1844,327),(1847,328),(1850,328),(1853,329)]
def refs : List (ℕ × ℕ) := [(49,106),(49,106),(50,106),(29,112),(30,112),(49,107),(31,112),(32,112),(32,112),(33,112),(34,112),(47,109),(36,112),(48,109),(49,109),(46,110),(46,110),(39,112),(47,110),(40,112),(40,112),(48,110),(41,112),(49,110),(42,112),(42,112),(43,112),(43,112),(44,112),(44,112),(45,112)]
theorem paid : PrimeHeightJob r job91 (job91.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B91S0
namespace B91S3
def caps : List (ℕ × ℕ) := [(1568,276),(1586,280),(1602,283),(1616,286),(1626,288),(1640,290),(1648,292),(1652,294),(1660,295),(1664,296),(1670,297),(1676,298),(1677,299)]
def refs : List (ℕ × ℕ) := [(6,112),(10,112),(13,112),(16,112),(18,112),(20,112),(22,112),(26,110),(47,104),(44,105),(45,105),(46,105),(26,111)]
theorem paid : PrimeHeightJob r job91 (job91.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
end B91S3
namespace B91S4
def caps : List (ℕ × ℕ) := [(1530,269),(1546,271),(1556,273),(1562,275),(1568,276),(1574,277),(1576,278),(1582,279),(1586,280),(1592,281),(1593,282)]
def refs : List (ℕ × ℕ) := [(112,624),(1,112),(3,112),(5,112),(6,112),(7,112),(8,112),(9,112),(10,112),(11,112),(11,112)]
theorem paid : PrimeHeightJob r job91 (job91.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
end B91S4
namespace B92S0
def caps : List (ℕ × ℕ) := [(1474,260),(1496,261),(1497,262),(1498,263),(1526,265),(1530,269),(1533,270),(1542,270),(1544,271),(1552,272),(1556,273),(1558,274),(1562,275),(1567,276)]
def refs : List (ℕ × ℕ) := [(4,109),(111,624),(111,624),(111,624),(112,624),(112,624),(0,112),(0,112),(1,112),(2,112),(3,112),(4,112),(5,112),(6,112)]
theorem paid : PrimeHeightJob r job92 (job92.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B92S0
namespace B92S2
def caps : List (ℕ × ℕ) := [(1412,248),(1413,249),(1416,250),(1442,251),(1443,252),(1446,255),(1454,256),(1465,256),(1470,256),(1474,260),(1475,261)]
def refs : List (ℕ × ℕ) := [(108,624),(108,624),(3,107),(109,624),(109,624),(109,624),(0,109),(110,624),(110,624),(4,109),(0,110)]
theorem paid : PrimeHeightJob r job92 (job92.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B92S2
namespace B92S3
def caps : List (ℕ × ℕ) := [(1342,235),(1362,237),(1370,241),(1386,242),(1392,245),(1410,246),(1413,249),(1416,250),(1438,251)]
def refs : List (ℕ × ℕ) := [(105,624),(106,624),(3,105),(107,624),(3,106),(108,624),(108,624),(3,107),(109,624)]
theorem paid : PrimeHeightJob r job92 (job92.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
end B92S3
namespace B92S4
def caps : List (ℕ × ℕ) := [(1288,228),(1314,229),(1315,230),(1316,231),(1317,232),(1328,233),(1330,233),(1331,233),(1332,233),(1333,233),(1334,233),(1336,233),(1337,233),(1338,233),(1339,233),(1340,233),(1341,234),(1342,235),(1343,236),(1344,237),(1345,237),(1346,237),(1348,237),(1349,237),(1350,237),(1351,237),(1352,237),(1354,237),(1355,237),(1356,237),(1357,237),(1359,237),(1360,237),(1361,237),(1362,237),(1363,238),(1365,240),(1366,240)]
def refs : List (ℕ × ℕ) := [(2,102),(104,624),(104,624),(104,624),(104,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624),(3,104),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(106,624),(2,105),(2,105)]
theorem paid : PrimeHeightJob r job92 (job92.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B92S4
namespace B93S0
def caps : List (ℕ × ℕ) := [(1265,224),(1284,225),(1285,226),(1286,227),(1288,228),(1289,229),(1290,229),(1291,229),(1292,229),(1294,229),(1295,229),(1296,229),(1297,229),(1298,229),(1299,229),(1301,229),(1302,229),(1303,229),(1304,229),(1305,229),(1306,229),(1308,229),(1309,229),(1310,229),(1311,229),(1312,229),(1313,229),(1314,229),(1315,230),(1316,231),(1317,232),(1318,233),(1319,233),(1320,233),(1322,233),(1323,233),(1324,233),(1325,233)]
def refs : List (ℕ × ℕ) := [(102,624),(103,624),(103,624),(103,624),(2,102),(2,102),(3,102),(3,102),(3,102),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(104,624),(105,624),(105,624),(105,624),(105,624),(105,624),(105,624)]
theorem paid : PrimeHeightJob r job93 (job93.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B93S0
namespace B93S1
def caps : List (ℕ × ℕ) := [(1239,219),(1240,220),(1262,221),(1264,223),(1265,224),(1270,225),(1279,225),(1284,225),(1288,228),(1298,229)]
def refs : List (ℕ × ℕ) := [(101,624),(101,624),(102,624),(102,624),(102,624),(103,624),(103,624),(103,624),(2,102),(104,624)]
theorem paid : PrimeHeightJob r job93 (job93.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B93S1
namespace B93S2
def caps : List (ℕ × ℕ) := [(1218,214),(1219,215),(1220,216),(1221,217),(1230,218),(1231,218),(1233,218),(1234,218),(1235,218),(1236,218),(1237,218),(1238,218),(1239,219),(1240,220),(1241,221),(1242,221),(1244,221),(1245,221),(1246,221),(1247,221),(1248,221),(1249,221),(1250,221),(1251,221),(1252,221),(1254,221),(1255,221),(1256,221),(1257,221),(1258,221),(1259,221),(1260,221),(1261,221),(1262,221),(1264,223),(1265,224)]
def refs : List (ℕ × ℕ) := [(100,624),(100,624),(100,624),(100,624),(101,624),(101,624),(101,624),(101,624),(101,624),(101,624),(101,624),(101,624),(101,624),(101,624),(2,100),(2,100),(2,100),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624),(102,624)]
theorem paid : PrimeHeightJob r job93 (job93.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B93S2
namespace B94S4
def caps : List (ℕ × ℕ) := [(933,169),(952,170),(953,171),(954,172),(968,173),(970,175),(978,176),(979,176),(980,176),(981,176),(982,176),(983,176),(984,176),(985,176),(986,176),(987,176),(988,176),(989,176),(990,176),(991,177),(992,178),(993,179),(994,179),(995,179),(996,179),(997,179),(998,179),(999,179),(1000,179),(1001,179),(1002,179),(1003,179),(1004,179)]
def refs : List (ℕ × ℕ) := [(86,624),(87,624),(87,624),(87,624),(88,624),(88,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(89,624),(90,624),(90,624),(90,624),(90,624),(90,624),(90,624),(90,624),(90,624),(90,624),(90,624),(90,624)]
theorem paid : PrimeHeightJob r job94 (job94.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B94S4
namespace B94S5
def caps : List (ℕ × ℕ) := [(929,166),(930,166),(931,167),(932,168),(933,169),(934,170),(935,170),(936,170),(937,170),(938,170),(939,170),(940,170),(941,170),(942,170),(943,170),(944,170),(945,170),(946,170),(947,170),(948,170),(949,170),(950,170),(951,170),(952,170),(953,171),(954,172)]
def refs : List (ℕ × ℕ) := [(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624)]
theorem paid : PrimeHeightJob r job94 (job94.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B94S5
namespace B95S0
def caps : List (ℕ × ℕ) := [(909,165),(928,166),(930,166),(931,167),(932,168),(933,169),(935,170),(941,170),(948,170)]
def refs : List (ℕ × ℕ) := [(85,624),(86,624),(86,624),(86,624),(86,624),(86,624),(87,624),(87,624),(87,624)]
theorem paid : PrimeHeightJob r job95 (job95.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B95S0
namespace B96S0
def caps : List (ℕ × ℕ) := [(777,143),(781,144),(782,144),(783,144),(784,144),(785,144),(786,144),(787,144),(788,144),(789,144),(790,144),(791,144),(792,144),(793,145),(794,146),(795,146),(796,146),(797,146),(798,146),(799,146),(800,146),(801,146)]
def refs : List (ℕ × ℕ) := [(77,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(78,624),(79,624),(79,624),(79,624),(79,624),(79,624),(79,624),(79,624)]
theorem paid : PrimeHeightJob r job96 (job96.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B96S0
namespace B98S4
def caps : List (ℕ × ℕ) := [(481,92),(490,93),(491,93),(492,93),(493,94),(494,94),(495,94),(496,94),(497,94),(498,94),(499,94),(500,94),(501,94),(502,94)]
def refs : List (ℕ × ℕ) := [(54,624),(55,624),(55,624),(55,624),(55,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624)]
theorem paid : PrimeHeightJob r job98 (job98.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B98S4
namespace B98S5
def caps : List (ℕ × ℕ) := [(478,91),(479,91),(480,91),(481,92),(482,93),(483,93),(484,93),(485,93),(486,93),(487,93),(488,93),(489,93)]
def refs : List (ℕ × ℕ) := [(54,624),(54,624),(54,624),(54,624),(54,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624)]
theorem paid : PrimeHeightJob r job98 (job98.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B98S5
namespace B99S0
def caps : List (ℕ × ℕ) := [(462,88),(470,89),(471,90),(474,91),(475,91),(476,91),(477,91),(478,91),(479,91),(480,91),(481,92),(482,93),(483,93),(484,93),(485,93)]
def refs : List (ℕ × ℕ) := [(52,624),(53,624),(53,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(55,624),(55,624),(55,624)]
theorem paid : PrimeHeightJob r job99 (job99.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B99S0
namespace B100S3
def caps : List (ℕ × ℕ) := [(354,68),(362,69),(363,70),(369,71)]
def refs : List (ℕ × ℕ) := [(48,624),(49,624),(49,624),(50,624)]
theorem paid : PrimeHeightJob r job100 (job100.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
end B100S3
namespace B101S0
def caps : List (ℕ × ℕ) := [(336,65),(339,66),(340,66),(341,66),(342,66),(343,66),(344,66),(345,66),(346,66),(347,67)]
def refs : List (ℕ × ℕ) := [(46,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S0
namespace B101S1
def caps : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(338,66),(340,66),(342,66)]
def refs : List (ℕ × ℕ) := [(43,624),(44,624),(45,624),(46,624),(47,624),(47,624),(47,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S1
namespace B101S2
def caps : List (ℕ × ℕ) := [(310,61),(318,62),(319,63),(320,63),(321,63),(322,63),(323,63),(324,63),(325,64)]
def refs : List (ℕ × ℕ) := [(42,624),(43,624),(43,624),(44,624),(44,624),(44,624),(44,624),(44,624),(44,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S2
namespace B101S3
def caps : List (ℕ × ℕ) := [(304,60),(310,61),(311,62),(312,62),(313,62),(314,62),(315,62),(316,62)]
def refs : List (ℕ × ℕ) := [(41,624),(42,624),(42,624),(43,624),(43,624),(43,624),(43,624),(43,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S3
namespace B102S0
def caps : List (ℕ × ℕ) := [(272,55),(278,56),(287,57),(288,57),(289,58),(290,58),(291,58),(292,58),(293,58)]
def refs : List (ℕ × ℕ) := [(37,624),(38,624),(39,624),(39,624),(39,624),(40,624),(40,624),(40,624),(40,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S0
namespace B102S3
def caps : List (ℕ × ℕ) := [(246,50),(252,51),(259,52),(260,52),(261,53),(262,53),(263,53),(264,53),(265,53)]
def refs : List (ℕ × ℕ) := [(33,624),(34,624),(35,624),(35,624),(35,624),(36,624),(36,624),(36,624),(36,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S3
namespace B102S4
def caps : List (ℕ × ℕ) := [(246,50),(247,51),(248,51),(249,51),(250,51),(251,51)]
def refs : List (ℕ × ℕ) := [(33,624),(33,624),(34,624),(34,624),(34,624),(34,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S4
namespace B103S1
def caps : List (ℕ × ℕ) := [(230,47),(234,48),(235,48),(236,48),(237,48),(238,48),(239,48)]
def refs : List (ℕ × ℕ) := [(31,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S1
namespace B103S2
def caps : List (ℕ × ℕ) := [(228,47),(229,47),(230,47),(231,48),(232,48),(233,48)]
def refs : List (ℕ × ℕ) := [(31,624),(31,624),(31,624),(31,624),(32,624),(32,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S2
namespace B103S4
def caps : List (ℕ × ℕ) := [(211,44),(212,44),(213,45),(214,45),(215,45)]
def refs : List (ℕ × ℕ) := [(29,624),(29,624),(29,624),(30,624),(30,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 237 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S4
#print axioms B103S4.paid
end ClosedCusp.Dyadic236.Wheel
