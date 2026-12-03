import RowWheel
import S8.RealRows.ActualS8Row306
import Caps67u4
import Caps73u4
import CapsGroup109
import CapsGroup113
import CapsGroup127
import CapsGroup97
namespace ClosedCusp.HighWheel.Wheel306At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row306
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ129K1 : List (ℕ×ℕ) := [(40290,5681),(40845,5761),(41475,5844),(42255,5946),(43050,6049),(44010,6169),(44805,6281),(45990,6420),(47280,6591),(47895,6673),(48615,6769),(48675,6778),(49410,6865),(50175,6974),(50280,6984),(50550,7008),(51210,7089),(52350,7230),(53580,7397),(54915,7570),(55140,7600),(55710,7672),(56370,7753),(56445,7759),(57135,7846),(58005,7953),(58230,7976),(58920,8068),(59310,8114),(59865,8193),(60915,8321),(62265,8476),(63645,8666),(64350,8758),(64860,8828),(65070,8856),(65355,8879),(65985,8966),(66630,9049),(66660,9054),(67380,9135),(68100,9227),(68505,9276),(68970,9343),(69450,9401),(69870,9444),(70995,9586),(72180,9730),(73080,9850),(74220,9996),(75690,10178),(77190,10364),(79020,10573),(80550,10768),(81450,10877)]
theorem paidJ129K1 : PrimeHeightJob row job129 (job129.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K1 ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : capsJ129K1.Sublist Caps127u15.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K1
def capsJ131K1 : List (ℕ×ℕ) := [(21190,3106),(21600,3172),(22140,3243),(22730,3324),(23420,3413),(24210,3516),(24450,3552),(24900,3614),(25030,3634),(25380,3682),(25920,3751),(25950,3757),(26580,3833),(27010,3895),(27240,3929),(28000,4028),(28180,4051),(28230,4053),(28570,4105),(28820,4140),(28950,4158),(29410,4218),(29560,4239),(29790,4262),(29950,4284),(30560,4363),(30870,4402),(31160,4438),(31230,4449),(32010,4549),(32090,4565),(32550,4624),(32890,4664),(32940,4671),(32960,4676),(33330,4725),(33460,4745),(33740,4773),(33860,4784),(33900,4792),(34410,4861),(35040,4939),(35100,4948),(35630,5030),(36180,5102),(36310,5115),(36960,5191),(37100,5212),(37550,5271),(37980,5324),(38950,5453),(39020,5465),(39080,5471),(39290,5494),(40000,5592),(40800,5694),(41190,5742),(42510,5913),(42750,5944),(44010,6103),(45000,6228),(45700,6318),(45770,6325),(47570,6559),(49700,6829),(52050,7124),(53430,7299)]
theorem paidJ131K1 : PrimeHeightJob row job131 (job131.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K1 ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : capsJ131K1.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K1
def capsJ132K0 : List (ℕ×ℕ) := [(19840,2931),(20290,2993),(20800,3059),(21360,3135),(21980,3221),(22680,3313),(22850,3340),(23290,3395),(23440,3417),(23750,3461),(24030,3499),(24270,3529),(24870,3606),(25480,3694),(26160,3785),(26440,3814),(26830,3869),(26950,3886),(27230,3927),(27660,3986),(27790,4003),(27840,4008),(28170,4049),(28690,4123),(29280,4196),(29970,4286),(30450,4349),(30750,4387),(30800,4392),(31200,4443),(31570,4500),(32040,4554),(32220,4579),(32530,4622),(33080,4691),(33730,4771),(34410,4861),(35210,4964),(36000,5077),(36960,5191),(37330,5242)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(16880,2530),(17190,2570),(17520,2613),(17890,2668),(18300,2723),(18760,2786),(19280,2856),(19560,2888),(19870,2936),(20210,2982),(20550,3029),(20590,3033),(21010,3090),(21330,3129),(21500,3154),(22020,3227),(22150,3245),(22380,3277),(22590,3306),(22840,3338),(23130,3377),(23270,3391),(23410,3412),(23760,3462),(24000,3492),(24130,3509),(24570,3568),(24850,3602),(25020,3632),(25550,3700),(25770,3731),(25920,3751),(26080,3774),(26100,3776),(26350,3804),(26610,3837),(26730,3852),(26880,3876),(27180,3917),(27390,3947),(27480,3960),(27800,4005),(28180,4051),(28590,4108),(29020,4167),(29490,4230),(29970,4286),(30340,4339),(30510,4359),(31210,4445),(31860,4536),(32610,4636),(33570,4753),(34480,4869),(35570,5018)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps97u10.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps97u10.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u10.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
def capsJ134K0 : List (ℕ×ℕ) := [(13408,2003),(13788,2053),(14224,2112),(14700,2179),(15216,2251),(15800,2330),(16472,2419),(17260,2523),(17632,2572),(17764,2594),(18000,2622),(18428,2677),(18860,2740),(19348,2804),(19884,2877),(20448,2957),(21120,3041),(21864,3139),(22684,3250),(23480,3349)]
theorem paidJ134K0 : PrimeHeightJob row job134 (job134.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ134K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K0
def capsJ134K1 : List (ℕ×ℕ) := [(11056,1675),(11368,1720),(11708,1768),(12104,1821),(12528,1883),(13028,1949),(13584,2023),(14224,2112),(14420,2139),(14684,2177),(14880,2206),(14944,2217),(15264,2256),(15588,2301),(15672,2308),(15936,2350),(16388,2406),(16596,2435),(16884,2475),(17360,2536),(17972,2619),(18624,2705),(19344,2803),(20172,2917),(21148,3045),(22240,3189),(22988,3292)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ135K0 : List (ℕ×ℕ) := [(8976,1387),(9196,1416),(9436,1451),(9736,1489),(10056,1536),(10428,1587),(10836,1645),(11272,1709),(11620,1757),(11760,1777),(11944,1801),(12192,1830),(12348,1855),(12448,1868),(12740,1907),(13024,1948),(13044,1952),(13380,1998),(13748,2049),(13808,2055),(14168,2103),(14184,2106),(14656,2173),(15192,2246),(15792,2328),(16444,2416),(17232,2518),(18112,2637),(18624,2705)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
def capsJ135K1 : List (ℕ×ℕ) := [(8860,1368),(9064,1399),(9288,1430),(9560,1467),(9888,1509),(10232,1561),(10644,1616),(11084,1681),(11456,1734),(11476,1737),(11616,1756),(11772,1781),(11996,1805),(12252,1839),(12500,1877),(12804,1916),(13132,1963),(13492,2013),(13900,2068),(14364,2130),(14856,2202),(14992,2221)]
theorem paidJ135K1 : PrimeHeightJob row job135 (job135.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ135K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K1
def capsJ136K0 : List (ℕ×ℕ) := [(7108,1120),(7264,1143),(7460,1167),(7700,1201),(7960,1239),(8232,1280),(8560,1325),(8912,1376),(9156,1412),(9288,1430),(9320,1434),(9424,1449),(9592,1471),(9784,1497),(9988,1529),(10232,1561),(10352,1575),(10480,1596),(10772,1637),(10980,1666),(11084,1681),(11340,1716),(11440,1732),(11844,1787),(12324,1850),(12852,1924),(13440,2005),(14124,2100),(14772,2188)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ137K0 : List (ℕ×ℕ) := [(6044,964),(6192,985),(6368,1010),(6556,1037),(6780,1070),(7028,1108),(7300,1148),(7648,1193),(7728,1207),(7872,1226),(8024,1249),(8188,1273),(8368,1298),(8452,1310),(8592,1327),(8828,1363),(8948,1381),(9052,1397),(9072,1400),(9336,1438),(9688,1481),(10056,1536),(10476,1595),(10960,1662),(11484,1738),(11720,1770)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ137K1 : List (ℕ×ℕ) := [(5740,917),(5880,938),(6036,962),(6216,988),(6416,1017),(6636,1050),(6880,1086),(7148,1126),(7284,1146),(7348,1157),(7460,1167),(7480,1170),(7596,1185),(7620,1189),(7728,1207),(7888,1228),(8048,1253),(8220,1278),(8412,1306),(8656,1336),(8908,1375),(9168,1415),(9480,1456),(9828,1504)]
theorem paidJ137K1 : PrimeHeightJob row job137 (job137.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ137K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K1
def capsJ138K0 : List (ℕ×ℕ) := [(4620,748),(4732,770),(4840,788),(4972,807),(5124,828),(5280,853),(5448,880),(5676,908),(5836,933),(5940,945),(6024,960),(6120,975),(6224,990),(6232,991),(6360,1009),(6500,1029),(6556,1037),(6644,1052),(6808,1075),(6936,1093),(6988,1102),(7188,1131),(7232,1138),(7412,1164),(7692,1200),(7996,1245),(8332,1294),(8724,1347),(9156,1412),(9300,1432)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
end ClosedCusp.HighWheel.Wheel306At0
