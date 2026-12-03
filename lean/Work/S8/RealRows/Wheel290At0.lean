import RowWheel
import S8.RealRows.ActualS8Row290
import Caps67u4
import Caps73u10
import Caps73u4
import CapsGroup109
import CapsGroup113
import CapsGroup127
namespace ClosedCusp.HighWheel.Wheel290At0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row290
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ124K0 : List (ℕ×ℕ) := [(37545,5330),(38100,5404),(38850,5496),(39705,5609),(40215,5670),(40635,5728),(40845,5761),(41535,5853),(41625,5864),(42255,5946),(42690,6002),(42975,6041),(43110,6056),(43530,6114),(43950,6157),(44070,6179),(44295,6203),(45075,6310),(45150,6315),(45390,6348),(45990,6420),(46080,6429),(46380,6476),(46770,6521),(46995,6546),(47040,6552),(47460,6614),(47700,6647),(48120,6701),(48210,6712),(48960,6821),(49095,6837),(49170,6844),(49350,6856),(49770,6913),(49860,6929),(50340,6988),(50400,6993),(50595,7017),(50895,7055),(51195,7086),(52050,7198),(52110,7201),(52140,7206),(52740,7281),(52950,7317),(53340,7362),(53400,7374),(53760,7429),(53790,7435),(53910,7447),(53985,7456),(54540,7526),(54645,7540),(54870,7560),(55245,7614),(56010,7713),(56205,7734),(56370,7753),(56955,7819),(57375,7873),(57585,7901),(57960,7945),(58020,7955),(58275,7987),(58800,8056),(58965,8078),(59085,8093),(59775,8181),(60330,8249),(60345,8254),(60405,8262),(60645,8289),(60750,8296),(61185,8362),(61650,8411),(61710,8421),(61815,8431),(62370,8491),(62565,8521),(62670,8539),(63135,8606),(63780,8685),(63885,8699),(64560,8778),(64890,8834),(65460,8899),(66330,9003),(66465,9022),(66840,9067),(67395,9139),(67755,9180),(68565,9290),(69450,9401),(69720,9429),(71190,9610),(71730,9669),(72570,9777),(74010,9967),(75780,10188),(77430,10391)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps113u15.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps113u15.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u15.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
def capsJ126K0 : List (ℕ×ℕ) := [(25780,3733),(26340,3803),(26940,3883),(27590,3973),(28320,4067),(29050,4173),(29340,4208),(29790,4262),(29950,4284),(30310,4334),(30870,4402),(30910,4412),(31520,4491),(32050,4556),(32170,4576),(33000,4681),(33100,4695),(33450,4742),(33940,4796),(34480,4869),(34980,4933),(35110,4949),(35730,5039),(36070,5086),(36420,5129),(37190,5229),(37350,5246),(37920,5317),(38020,5333),(38140,5352),(38520,5396),(38970,5456),(39460,5519),(39990,5590),(40600,5664),(41070,5721),(41220,5747),(41970,5836),(42400,5897),(42810,5946),(43370,6021),(43560,6038),(44590,6173),(45690,6316),(46960,6474),(48310,6644),(49740,6837)]
theorem paidJ126K0 : PrimeHeightJob row job126 (job126.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K0 ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : capsJ126K0.Sublist Caps109u10.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u10.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K0
def capsJ126K1 : List (ℕ×ℕ) := [(23940,3486),(24420,3547),(24930,3622),(25540,3698),(26190,3788),(26940,3883),(27230,3927),(27650,3984),(27750,3996),(28150,4045),(28650,4117),(28670,4120),(28930,4155),(29280,4196),(29950,4284),(30710,4380),(30910,4412),(31360,4463),(31550,4495),(31800,4527),(32300,4589),(32500,4615),(32890,4664),(33090,4693),(33510,4748),(34200,4829),(34980,4933),(35230,4968),(35550,5013),(35810,5052),(35940,5067),(36350,5119),(36750,5166),(37190,5229),(37770,5296),(38390,5380),(39010,5463),(39720,5557),(40560,5660),(41530,5781),(42520,5915),(43180,5999)]
theorem paidJ126K1 : PrimeHeightJob row job126 (job126.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K1 ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : capsJ126K1.Sublist Caps109u10.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u10.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K1
def capsJ127K0 : List (ℕ×ℕ) := [(19440,2875),(19740,2916),(20100,2968),(20480,3021),(20880,3074),(21360,3135),(21870,3206),(22020,3227),(22320,3266),(22420,3287),(22660,3310),(23040,3361),(23100,3371),(23440,3417),(23830,3472),(23870,3476),(24390,3541),(24680,3583),(24910,3618),(24930,3622),(25140,3649),(25350,3679),(25480,3694),(25590,3709),(25890,3743),(26110,3778),(26190,3788),(26580,3833),(26700,3846),(26840,3871),(26860,3873),(26970,3888),(27390,3947),(27650,3984),(27840,4008),(28350,4071),(28360,4074),(28500,4095),(28530,4099),(28650,4117),(28810,4138),(28910,4150),(28950,4158),(29170,4181),(29380,4214),(29520,4231),(29530,4232),(29650,4244),(29940,4282),(30230,4321),(30240,4322),(30610,4367),(30630,4370),(31000,4421),(31050,4425),(31460,4477),(31900,4543),(31920,4545),(32410,4608),(32940,4671),(33000,4681),(33700,4766),(34110,4820),(34470,4866),(34990,4934),(35300,4979),(36160,5099),(37150,5223),(38300,5366),(39550,5528),(39920,5580)]
theorem paidJ127K0 : PrimeHeightJob row job127 (job127.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K0 ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : capsJ127K0.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K0
def capsJ128K0 : List (ℕ×ℕ) := [(17610,2629),(17870,2664),(18150,2703),(18430,2739),(18760,2786),(19160,2838),(19590,2895),(19950,2946),(20060,2961),(20190,2978),(20430,3014),(20600,3035),(20620,3040),(20950,3076),(21260,3118),(21320,3128),(21690,3183),(21790,3198),(22050,3231),(22460,3292),(22590,3306),(22790,3328),(22920,3352),(22980,3357),(23180,3384),(23430,3415),(23500,3420),(23700,3452),(24000,3492),(24120,3507),(24290,3533),(24660,3578),(24770,3599),(24980,3631),(25350,3679),(25580,3707),(25680,3718),(25780,3733),(25910,3749),(26050,3768),(26190,3788),(26290,3795),(26370,3807),(26580,3833),(26800,3862),(26860,3873),(27010,3895),(27220,3925),(27470,3958),(27690,3990),(27990,4025),(28150,4045),(28230,4053),(28260,4059),(28590,4108),(28930,4155),(29320,4204),(29780,4260),(30280,4329),(30860,4401),(31470,4479),(32130,4569)]
theorem paidJ128K0 : PrimeHeightJob row job128 (job128.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K0 ⊆ Caps73u10.bounds := List.Sublist.subset (by decide +kernel : capsJ128K0.Sublist Caps73u10.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u10.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K0
def capsJ129K0 : List (ℕ×ℕ) := [(12196,1831),(12484,1874),(12816,1919),(13172,1969),(13584,2023),(14032,2088),(14524,2157),(15040,2229),(15444,2279),(15680,2310),(15924,2347),(16204,2384),(16524,2426),(16876,2474),(17280,2526),(17708,2586),(18192,2650),(18748,2721),(19356,2806),(20040,2897),(20744,2993)]
theorem paidJ129K0 : PrimeHeightJob row job129 (job129.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ129K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K0
def capsJ129K1 : List (ℕ×ℕ) := [(10532,1601),(10780,1639),(11068,1678),(11372,1721),(11720,1770),(12120,1824),(12564,1886),(13080,1955),(13308,1985),(13536,2017),(13668,2036),(13780,2052),(14032,2088),(14336,2127),(14656,2173),(14988,2220),(15052,2231),(15264,2256),(15340,2268),(15772,2324),(16252,2391),(16772,2459),(17384,2541),(18104,2635),(18884,2744),(19476,2827)]
theorem paidJ129K1 : PrimeHeightJob row job129 (job129.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ129K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K1
def capsJ130K0 : List (ℕ×ℕ) := [(8540,1323),(8748,1351),(8964,1384),(9212,1418),(9484,1457),(9808,1500),(10152,1551),(10576,1606),(10720,1629),(10860,1651),(11044,1673),(11228,1701),(11424,1728),(11564,1747),(11640,1759),(11912,1793),(12188,1829),(12224,1835),(12528,1883),(12860,1926),(12900,1929),(13096,1959),(13292,1983),(13744,2048),(14252,2117),(14796,2193),(15444,2279),(16176,2378),(16684,2450)]
theorem paidJ130K0 : PrimeHeightJob row job130 (job130.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K0 ⊆ Caps127u4.bounds := List.Sublist.subset (by decide +kernel : capsJ130K0.Sublist Caps127u4.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K0
def capsJ131K0 : List (ℕ×ℕ) := [(8332,1294),(8536,1322),(8760,1353),(8988,1390),(9260,1426),(9580,1469),(9952,1519),(10372,1579),(10480,1596),(10596,1610),(10672,1619),(10844,1648),(11056,1675),(11268,1708),(11512,1741),(11760,1777),(12080,1817),(12420,1865),(12816,1919),(13240,1980),(13408,2003)]
theorem paidJ131K0 : PrimeHeightJob row job131 (job131.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ131K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K0
def capsJ131K1 : List (ℕ×ℕ) := [(6936,1093),(7084,1116),(7236,1139),(7412,1164),(7636,1192),(7888,1228),(8152,1269),(8452,1310),(8688,1341),(8820,1360),(8952,1382),(9084,1402),(9216,1419),(9244,1423),(9420,1448),(9636,1476),(9692,1482),(9888,1509),(10132,1549),(10220,1559),(10340,1573),(10428,1587),(10756,1634),(11104,1685),(11508,1740),(11952,1802),(12472,1872),(13064,1953),(13080,1955)]
theorem paidJ131K1 : PrimeHeightJob row job131 (job131.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K1 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ131K1.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K1
def capsJ132K0 : List (ℕ×ℕ) := [(5728,914),(5840,934),(5988,952),(6136,977),(6300,1001),(6484,1028),(6688,1058),(6916,1091),(7080,1115),(7144,1125),(7156,1128),(7204,1135),(7264,1143),(7332,1154),(7416,1165),(7460,1167),(7516,1177),(7652,1194),(7800,1215),(7804,1217),(7960,1239),(8120,1264),(8188,1273),(8304,1290),(8520,1319),(8572,1326),(8760,1353),(9000,1392),(9288,1430),(9636,1476),(10008,1531),(10444,1590),(10780,1639)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(5652,905),(5784,924),(5940,945),(6100,972),(6280,998),(6484,1028),(6724,1061),(6980,1100),(7004,1104),(7020,1107),(7084,1116),(7168,1129),(7260,1142),(7348,1157),(7488,1171),(7644,1193),(7804,1217),(7992,1244),(8192,1274),(8412,1306),(8684,1340),(8792,1356)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
end ClosedCusp.HighWheel.Wheel290At0
