import Caps73u1
import Caps73u4
import LegendreP2.Proofs.H25.Registry
import WheelRow24Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c641bounds : List (ℕ × ℕ) := [(10932,1660),(11200,1698),(11508,1740),(11844,1787),(12256,1840),(12696,1904),(13180,1972),(13740,2047),(13980,2079),(14196,2108),(14228,2113),(14476,2150),(14772,2188),(15060,2232),(15420,2276),(15800,2330),(16228,2388),(16708,2453),(17276,2525),(17908,2611),(18284,2662)]
def c641tree : CapTree := (.slab .leaf .leaf)
theorem c641 : PaidIndex 24 641 := by
  have sub : c641bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c641bounds.Sublist Caps73u4.bounds)
  exact c641tree.paid (domain := p73.wheel) (blocks := c641bounds) (fun c h => Caps73u4.sound c (sub h)) 24 641 (by decide +kernel)
def c642bounds : List (ℕ × ℕ) := [(10644,1616),(10912,1658),(11208,1700),(11556,1746),(11940,1799),(12368,1860),(12868,1927),(13424,2004),(13560,2021),(13760,2051),(13808,2055),(14076,2092),(14376,2133),(14700,2179),(15028,2228),(15428,2278),(15868,2338),(16380,2405),(16940,2483),(17588,2568),(17708,2586)]
def c642tree : CapTree := (.slab .leaf .leaf)
theorem c642 : PaidIndex 24 642 := by
  have sub : c642bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c642bounds.Sublist Caps73u4.bounds)
  exact c642tree.paid (domain := p73.wheel) (blocks := c642bounds) (fun c h => Caps73u4.sound c (sub h)) 24 642 (by decide +kernel)
def c643bounds : List (ℕ × ℕ) := [(10296,1568),(10572,1605),(10844,1648),(11136,1690),(11464,1736),(11844,1787),(12292,1845),(12804,1916),(13116,1961),(13324,1988),(13340,1991),(13552,2020),(13808,2055),(14080,2094),(14388,2135),(14708,2182),(15048,2230),(15456,2281),(15896,2344),(16416,2411),(16976,2489),(17152,2511)]
def c643tree : CapTree := (.slab .leaf .leaf)
theorem c643 : PaidIndex 24 643 := by
  have sub : c643bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c643bounds.Sublist Caps73u4.bounds)
  exact c643tree.paid (domain := p73.wheel) (blocks := c643bounds) (fun c h => Caps73u4.sound c (sub h)) 24 643 (by decide +kernel)
def c644bounds : List (ℕ × ℕ) := [(9984,1528),(10236,1562),(10548,1602),(10860,1651),(11204,1699),(11600,1753),(12068,1815),(12600,1889),(12740,1907),(12932,1934),(12956,1940),(13184,1973),(13452,2007),(13744,2048),(14076,2092),(14440,2143),(14848,2199),(15292,2261),(15796,2329),(16380,2405),(16612,2439)]
def c644tree : CapTree := (.slab .leaf .leaf)
theorem c644 : PaidIndex 24 644 := by
  have sub : c644bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c644bounds.Sublist Caps73u4.bounds)
  exact c644tree.paid (domain := p73.wheel) (blocks := c644bounds) (fun c h => Caps73u4.sound c (sub h)) 24 644 (by decide +kernel)
def c645bounds : List (ℕ × ℕ) := [(9704,1484),(9960,1521),(10232,1561),(10548,1602),(10888,1653),(11260,1706),(11688,1764),(12196,1831),(12332,1852),(12516,1880),(12536,1884),(12740,1907),(12964,1942),(13216,1977),(13508,2015),(13844,2060),(14220,2111),(14596,2168),(15008,2225),(15516,2288),(16060,2366),(16092,2369)]
def c645tree : CapTree := (.slab .leaf .leaf)
theorem c645 : PaidIndex 24 645 := by
  have sub : c645bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c645bounds.Sublist Caps73u4.bounds)
  exact c645tree.paid (domain := p73.wheel) (blocks := c645bounds) (fun c h => Caps73u4.sound c (sub h)) 24 645 (by decide +kernel)
def c646bounds : List (ℕ × ℕ) := [(9408,1446),(9684,1480),(9964,1523),(10284,1567),(10664,1618),(11064,1677),(11508,1740),(11976,1803),(12048,1810),(12152,1827),(12208,1833),(12448,1868),(12700,1905),(12992,1944),(13324,1988),(13684,2038),(14080,2094),(14508,2154),(14988,2220),(15556,2294),(15584,2300)]
def c646tree : CapTree := (.slab .leaf .leaf)
theorem c646 : PaidIndex 24 646 := by
  have sub : c646bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c646bounds.Sublist Caps73u4.bounds)
  exact c646tree.paid (domain := p73.wheel) (blocks := c646bounds) (fun c h => Caps73u4.sound c (sub h)) 24 646 (by decide +kernel)
def c647bounds : List (ℕ × ℕ) := [(9092,1404),(9300,1432),(9532,1464),(9812,1501),(10104,1545),(10448,1591),(10836,1645),(11260,1706),(11576,1749),(11732,1773),(11736,1774),(11780,1782),(11932,1798),(12184,1828),(12436,1867),(12700,1905),(13012,1946),(13356,1994),(13736,2046),(14180,2105),(14656,2173),(15096,2237)]
def c647tree : CapTree := (.slab .leaf .leaf)
theorem c647 : PaidIndex 24 647 := by
  have sub : c647bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c647bounds.Sublist Caps73u4.bounds)
  exact c647tree.paid (domain := p73.wheel) (blocks := c647bounds) (fun c h => Caps73u4.sound c (sub h)) 24 647 (by decide +kernel)
def c648bounds : List (ℕ × ℕ) := [(8832,1364),(9004,1394),(9240,1421),(9492,1458),(9792,1498),(10104,1545),(10476,1595),(10888,1653),(11208,1700),(11356,1718),(11372,1721),(11420,1728),(11556,1746),(11740,1775),(11976,1803),(12252,1839),(12520,1882),(12844,1923),(13180,1972),(13584,2023),(14024,2086),(14508,2154),(14620,2171)]
def c648tree : CapTree := (.slab .leaf .leaf)
theorem c648 : PaidIndex 24 648 := by
  have sub : c648bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c648bounds.Sublist Caps73u4.bounds)
  exact c648tree.paid (domain := p73.wheel) (blocks := c648bounds) (fun c h => Caps73u4.sound c (sub h)) 24 648 (by decide +kernel)
def c649bounds : List (ℕ × ℕ) := [(8608,1329),(8828,1363),(9060,1397),(9320,1434),(9636,1476),(9972,1525),(10372,1579),(10820,1642),(10888,1653),(11064,1677),(11072,1679),(11244,1704),(11440,1732),(11676,1762),(11940,1799),(12252,1839),(12568,1887),(12944,1936),(13356,1994),(13824,2058),(14160,2103)]
def c649tree : CapTree := (.slab .leaf .leaf)
theorem c649 : PaidIndex 24 649 := by
  have sub : c649bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c649bounds.Sublist Caps73u4.bounds)
  exact c649tree.paid (domain := p73.wheel) (blocks := c649bounds) (fun c h => Caps73u4.sound c (sub h)) 24 649 (by decide +kernel)
def c650bounds : List (ℕ × ℕ) := [(8328,1293),(8536,1322),(8764,1355),(8992,1391),(9272,1428),(9600,1472),(9968,1524),(10408,1583),(10584,1607),(10732,1631),(10764,1635),(10964,1663),(11172,1694),(11412,1726),(11684,1763),(11996,1805),(12336,1853),(12708,1906),(13132,1963),(13620,2029),(13716,2045)]
def c650tree : CapTree := (.slab .leaf .leaf)
theorem c650 : PaidIndex 24 650 := by
  have sub : c650bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c650bounds.Sublist Caps73u4.bounds)
  exact c650tree.paid (domain := p73.wheel) (blocks := c650bounds) (fun c h => Caps73u4.sound c (sub h)) 24 650 (by decide +kernel)
def c651bounds : List (ℕ × ℕ) := [(8076,1257),(8260,1285),(8488,1314),(8748,1351),(9000,1392),(9300,1432),(9684,1480),(10080,1540),(10232,1561),(10404,1583),(10416,1584),(10624,1613),(10836,1645),(11068,1678),(11308,1714),(11580,1750),(11912,1793),(12292,1845),(12684,1902),(13144,1964),(13284,1982)]
def c651tree : CapTree := (.slab .leaf .leaf)
theorem c651 : PaidIndex 24 651 := by
  have sub : c651bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c651bounds.Sublist Caps73u4.bounds)
  exact c651tree.paid (domain := p73.wheel) (blocks := c651bounds) (fun c h => Caps73u4.sound c (sub h)) 24 651 (by decide +kernel)
def c652bounds : List (ℕ × ℕ) := [(7840,1221),(8024,1249),(8220,1278),(8448,1309),(8720,1346),(8984,1389),(9288,1430),(9684,1480),(9932,1515),(10068,1539),(10084,1542),(10232,1561),(10424,1586),(10644,1616),(10852,1650),(11088,1682),(11360,1719),(11648,1761),(11996,1805),(12364,1859),(12804,1916),(12868,1927)]
def c652tree : CapTree := (.slab .leaf .leaf)
theorem c652 : PaidIndex 24 652 := by
  have sub : c652bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c652bounds.Sublist Caps73u4.bounds)
  exact c652tree.paid (domain := p73.wheel) (blocks := c652bounds) (fun c h => Caps73u4.sound c (sub h)) 24 652 (by decide +kernel)
def c653bounds : List (ℕ × ℕ) := [(7704,1202),(7888,1228),(8076,1257),(8272,1287),(8512,1318),(8792,1356),(9076,1401),(9408,1446),(9756,1492),(9776,1496),(9904,1513),(10056,1536),(10220,1559),(10420,1585),(10644,1616),(10852,1650),(11088,1682),(11360,1719),(11676,1762),(12048,1810),(12448,1868),(12464,1871)]
def c653tree : CapTree := (.slab .leaf .leaf)
theorem c653 : PaidIndex 24 653 := by
  have sub : c653bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c653bounds.Sublist Caps73u4.bounds)
  exact c653tree.paid (domain := p73.wheel) (blocks := c653bounds) (fun c h => Caps73u4.sound c (sub h)) 24 653 (by decide +kernel)
def c654bounds : List (ℕ × ℕ) := [(7620,1189),(7828,1218),(8040,1251),(8260,1285),(8532,1321),(8832,1364),(9156,1412),(9532,1464),(9608,1474),(9624,1475),(9768,1494),(9952,1519),(10120,1548),(10348,1574),(10596,1610),(10844,1648),(11116,1687),(11424,1728),(11760,1777),(12192,1830),(12264,1841)]
def c654tree : CapTree := (.slab .leaf .leaf)
theorem c654 : PaidIndex 24 654 := by
  have sub : c654bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c654bounds.Sublist Caps73u4.bounds)
  exact c654tree.paid (domain := p73.wheel) (blocks := c654bounds) (fun c h => Caps73u4.sound c (sub h)) 24 654 (by decide +kernel)
def c655bounds : List (ℕ × ℕ) := [(7336,1155),(7500,1173),(7692,1200),(7908,1231),(8132,1266),(8400,1302),(8704,1344),(9000,1392),(9288,1430),(9364,1441),(9408,1446),(9476,1456),(9548,1465),(9728,1487),(9932,1515),(10112,1547),(10352,1575),(10616,1612),(10888,1653),(11188,1696),(11524,1742),(11924,1795),(12072,1816)]
def c655tree : CapTree := (.slab .leaf .leaf)
theorem c655 : PaidIndex 24 655 := by
  have sub : c655bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c655bounds.Sublist Caps73u4.bounds)
  exact c655tree.paid (domain := p73.wheel) (blocks := c655bounds) (fun c h => Caps73u4.sound c (sub h)) 24 655 (by decide +kernel)
def c656bounds : List (ℕ × ℕ) := [(7132,1124),(7268,1145),(7460,1167),(7672,1198),(7920,1232),(8184,1272),(8488,1314),(8828,1363),(8992,1391),(9100,1405),(9188,1416),(9240,1421),(9384,1444),(9552,1466),(9756,1492),(9968,1524),(10192,1557),(10456,1592),(10756,1634),(11084,1681),(11440,1732),(11692,1766)]
def c656tree : CapTree := (.slab .leaf .leaf)
theorem c656 : PaidIndex 24 656 := by
  have sub : c656bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c656bounds.Sublist Caps73u4.bounds)
  exact c656tree.paid (domain := p73.wheel) (blocks := c656bounds) (fun c h => Caps73u4.sound c (sub h)) 24 656 (by decide +kernel)
def c657bounds : List (ℕ × ℕ) := [(6936,1093),(7088,1117),(7256,1141),(7464,1168),(7704,1202),(7968,1240),(8248,1283),(8600,1328),(8752,1352),(8872,1371),(8908,1375),(8988,1390),(9128,1408),(9288,1430),(9464,1455),(9700,1483),(9952,1519),(10220,1559),(10532,1601),(10852,1650),(11208,1700),(11324,1715)]
def c657tree : CapTree := (.slab .leaf .leaf)
theorem c657 : PaidIndex 24 657 := by
  have sub : c657bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c657bounds.Sublist Caps73u4.bounds)
  exact c657tree.paid (domain := p73.wheel) (blocks := c657bounds) (fun c h => Caps73u4.sound c (sub h)) 24 657 (by decide +kernel)
def c658bounds : List (ℕ × ℕ) := [(6740,1064),(6888,1087),(7056,1111),(7232,1138),(7460,1167),(7712,1204),(7992,1244),(8304,1290),(8488,1314),(8624,1333),(8632,1335),(8760,1353),(8908,1375),(9064,1399),(9244,1423),(9436,1451),(9688,1481),(9960,1521),(10252,1564),(10596,1610),(10968,1664)]
def c658tree : CapTree := (.slab .leaf .leaf)
theorem c658 : PaidIndex 24 658 := by
  have sub : c658bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c658bounds.Sublist Caps73u4.bounds)
  exact c658tree.paid (domain := p73.wheel) (blocks := c658bounds) (fun c h => Caps73u4.sound c (sub h)) 24 658 (by decide +kernel)
def c659bounds : List (ℕ × ℕ) := [(6552,1036),(6724,1061),(6904,1089),(7096,1118),(7308,1149),(7592,1184),(7896,1229),(8220,1278),(8224,1279),(8336,1295),(8368,1298),(8488,1314),(8668,1338),(8852,1366),(9032,1395),(9244,1423),(9484,1457),(9768,1494),(10068,1539),(10428,1587),(10624,1613)]
def c659tree : CapTree := (.slab .leaf .leaf)
theorem c659 : PaidIndex 24 659 := by
  have sub : c659bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c659bounds.Sublist Caps73u4.bounds)
  exact c659tree.paid (domain := p73.wheel) (blocks := c659bounds) (fun c h => Caps73u4.sound c (sub h)) 24 659 (by decide +kernel)
def c660bounds : List (ℕ × ℕ) := [(6336,1006),(6480,1026),(6636,1050),(6808,1075),(6996,1103),(7200,1133),(7460,1167),(7760,1209),(7968,1240),(8072,1256),(8076,1257),(8112,1263),(8188,1273),(8320,1291),(8476,1312),(8664,1337),(8852,1366),(9036,1396),(9256,1425),(9508,1460),(9796,1499),(10104,1545),(10288,1568)]
def c660tree : CapTree := (.slab .leaf .leaf)
theorem c660 : PaidIndex 24 660 := by
  have sub : c660bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c660bounds.Sublist Caps73u4.bounds)
  exact c660tree.paid (domain := p73.wheel) (blocks := c660bounds) (fun c h => Caps73u4.sound c (sub h)) 24 660 (by decide +kernel)
def c661bounds : List (ℕ × ℕ) := [(6128,976),(6256,993),(6400,1014),(6556,1037),(6724,1061),(6908,1090),(7108,1120),(7320,1151),(7600,1186),(7704,1202),(7800,1215),(7864,1225),(7896,1229),(7996,1245),(8100,1261),(8208,1277),(8332,1294),(8488,1314),(8668,1338),(8856,1367),(9060,1397),(9280,1429),(9528,1463),(9820,1503),(9968,1524)]
def c661tree : CapTree := (.slab .leaf .leaf)
theorem c661 : PaidIndex 24 661 := by
  have sub : c661bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c661bounds.Sublist Caps73u4.bounds)
  exact c661tree.paid (domain := p73.wheel) (blocks := c661bounds) (fun c h => Caps73u4.sound c (sub h)) 24 661 (by decide +kernel)
def c662bounds : List (ℕ × ℕ) := [(5988,952),(6128,976),(6284,999),(6468,1024),(6652,1054),(6876,1084),(7112,1121),(7360,1159),(7492,1172),(7608,1188),(7624,1191),(7728,1207),(7872,1226),(8024,1249),(8188,1273),(8380,1299),(8608,1329),(8832,1364),(9076,1401),(9352,1440),(9652,1479)]
def c662tree : CapTree := (.slab .leaf .leaf)
theorem c662 : PaidIndex 24 662 := by
  have sub : c662bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c662bounds.Sublist Caps73u4.bounds)
  exact c662tree.paid (domain := p73.wheel) (blocks := c662bounds) (fun c h => Caps73u4.sound c (sub h)) 24 662 (by decide +kernel)
def c663bounds : List (ℕ × ℕ) := [(5788,925),(5940,945),(6096,970),(6268,995),(6452,1023),(6648,1053),(6876,1084),(7124,1123),(7232,1138),(7308,1149),(7392,1161),(7500,1173),(7628,1191),(7776,1211),(7940,1235),(8100,1261),(8272,1287),(8488,1314),(8724,1347),(8964,1384),(9248,1424),(9348,1440)]
def c663tree : CapTree := (.slab .leaf .leaf)
theorem c663 : PaidIndex 24 663 := by
  have sub : c663bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c663bounds.Sublist Caps73u4.bounds)
  exact c663tree.paid (domain := p73.wheel) (blocks := c663bounds) (fun c h => Caps73u4.sound c (sub h)) 24 663 (by decide +kernel)
def c664bounds : List (ℕ × ℕ) := [(5616,901),(5756,920),(5916,943),(6092,969),(6280,998),(6500,1029),(6744,1065),(7008,1105),(7024,1107),(7104,1119),(7164,1129),(7192,1132),(7284,1146),(7392,1161),(7516,1177),(7672,1198),(7856,1223),(8040,1251),(8236,1281),(8480,1313),(8752,1352),(9032,1395),(9056,1397)]
def c664tree : CapTree := (.slab .leaf .leaf)
theorem c664 : PaidIndex 24 664 := by
  have sub : c664bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c664bounds.Sublist Caps73u4.bounds)
  exact c664tree.paid (domain := p73.wheel) (blocks := c664bounds) (fun c h => Caps73u4.sound c (sub h)) 24 664 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨641, c641⟩,⟨642, c642⟩,⟨643, c643⟩,⟨644, c644⟩,⟨645, c645⟩,⟨646, c646⟩,⟨647, c647⟩,⟨648, c648⟩,⟨649, c649⟩,⟨650, c650⟩,⟨651, c651⟩,⟨652, c652⟩,⟨653, c653⟩,⟨654, c654⟩,⟨655, c655⟩,⟨656, c656⟩,⟨657, c657⟩,⟨658, c658⟩,⟨659, c659⟩,⟨660, c660⟩,⟨661, c661⟩,⟨662, c662⟩,⟨663, c663⟩,⟨664, c664⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c665bounds : List (ℕ × ℕ) := [(5432,877),(5556,893),(5728,914),(5908,942),(6100,972),(6312,1003),(6556,1037),(6820,1077),(6832,1078),(6916,1091),(6948,1096),(7024,1107),(7132,1124),(7256,1141),(7392,1161),(7580,1183),(7780,1213),(7996,1245),(8232,1280),(8500,1317),(8772,1356)]
def c665tree : CapTree := (.slab .leaf .leaf)
theorem c665 : PaidIndex 24 665 := by
  have sub : c665bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c665bounds.Sublist Caps73u4.bounds)
  exact c665tree.paid (domain := p73.wheel) (blocks := c665bounds) (fun c h => Caps73u4.sound c (sub h)) 24 665 (by decide +kernel)
def c666bounds : List (ℕ × ℕ) := [(5280,853),(5380,870),(5500,887),(5668,907),(5840,934),(6040,963),(6272,996),(6540,1034),(6612,1047),(6724,1061),(6732,1063),(6844,1079),(6972,1098),(7096,1118),(7232,1138),(7364,1160),(7572,1181),(7800,1215),(8040,1251),(8304,1290),(8496,1316)]
def c666tree : CapTree := (.slab .leaf .leaf)
theorem c666 : PaidIndex 24 666 := by
  have sub : c666bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c666bounds.Sublist Caps73u4.bounds)
  exact c666tree.paid (domain := p73.wheel) (blocks := c666bounds) (fun c h => Caps73u4.sound c (sub h)) 24 666 (by decide +kernel)
def c667bounds : List (ℕ × ℕ) := [(5136,831),(5260,850),(5380,870),(5532,889),(5732,915),(5956,948),(6204,986),(6420,1018),(6480,1026),(6528,1034),(6540,1034),(6648,1053),(6780,1070),(6928,1092),(7080,1115),(7240,1140),(7428,1166),(7660,1196),(7920,1232),(8196,1275),(8228,1280)]
def c667tree : CapTree := (.slab .leaf .leaf)
theorem c667 : PaidIndex 24 667 := by
  have sub : c667bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c667bounds.Sublist Caps73u4.bounds)
  exact c667tree.paid (domain := p73.wheel) (blocks := c667bounds) (fun c h => Caps73u4.sound c (sub h)) 24 667 (by decide +kernel)
def c668bounds : List (ℕ × ℕ) := [(4972,807),(5072,824),(5188,840),(5332,860),(5488,884),(5684,909),(5908,942),(6144,979),(6220,989),(6312,1003),(6328,1005),(6420,1018),(6540,1034),(6668,1055),(6808,1075),(6972,1098),(7132,1124),(7312,1150),(7528,1179),(7788,1214),(7968,1240)]
def c668tree : CapTree := (.slab .leaf .leaf)
theorem c668 : PaidIndex 24 668 := by
  have sub : c668bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c668bounds.Sublist Caps73u4.bounds)
  exact c668tree.paid (domain := p73.wheel) (blocks := c668bounds) (fun c h => Caps73u4.sound c (sub h)) 24 668 (by decide +kernel)
def c669bounds : List (ℕ × ℕ) := [(4904,795),(5008,813),(5128,830),(5260,850),(5392,872),(5556,893),(5760,921),(6000,955),(6112,974),(6136,977),(6204,986),(6292,1000),(6408,1015),(6520,1033),(6640,1051),(6780,1070),(6936,1093),(7096,1118),(7264,1143),(7488,1171),(7720,1206)]
def c669tree : CapTree := (.slab .leaf .leaf)
theorem c669 : PaidIndex 24 669 := by
  have sub : c669bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c669bounds.Sublist Caps73u4.bounds)
  exact c669tree.paid (domain := p73.wheel) (blocks := c669bounds) (fun c h => Caps73u4.sound c (sub h)) 24 669 (by decide +kernel)
def c670bounds : List (ℕ × ℕ) := [(4820,784),(4924,799),(5020,816),(5136,831),(5268,851),(5396,873),(5556,893),(5760,921),(6000,955),(6020,959),(6040,963),(6096,970),(6180,983),(6276,997),(6384,1012),(6512,1030),(6636,1050),(6780,1070),(6936,1093),(7104,1119),(7284,1146),(7504,1175),(7596,1185)]
def c670tree : CapTree := (.slab .leaf .leaf)
theorem c670 : PaidIndex 24 670 := by
  have sub : c670bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c670bounds.Sublist Caps73u4.bounds)
  exact c670tree.paid (domain := p73.wheel) (blocks := c670bounds) (fun c h => Caps73u4.sound c (sub h)) 24 670 (by decide +kernel)
def c671bounds : List (ℕ × ℕ) := [(4668,762),(4776,776),(4900,794),(5016,815),(5160,834),(5308,858),(5484,883),(5720,912),(5836,933),(5940,945),(5948,947),(6024,960),(6120,975),(6232,991),(6360,1009),(6500,1029),(6644,1052),(6808,1075),(6988,1102),(7188,1131),(7412,1164),(7476,1170)]
def c671tree : CapTree := (.slab .leaf .leaf)
theorem c671 : PaidIndex 24 671 := by
  have sub : c671bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c671bounds.Sublist Caps73u4.bounds)
  exact c671tree.paid (domain := p73.wheel) (blocks := c671bounds) (fun c h => Caps73u4.sound c (sub h)) 24 671 (by decide +kernel)
def c672bounds : List (ℕ × ℕ) := [(4528,740),(4636,753),(4740,771),(4840,788),(4964,805),(5112,826),(5260,850),(5416,875),(5616,901),(5644,904),(5728,914),(5764,922),(5808,927),(5888,940),(5992,953),(6096,970),(6208,987),(6328,1005),(6468,1024),(6612,1047),(6780,1070),(6972,1098),(7168,1129),(7240,1140)]
def c672tree : CapTree := (.slab .leaf .leaf)
theorem c672 : PaidIndex 24 672 := by
  have sub : c672bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c672bounds.Sublist Caps73u4.bounds)
  exact c672tree.paid (domain := p73.wheel) (blocks := c672bounds) (fun c h => Caps73u4.sound c (sub h)) 24 672 (by decide +kernel)
def c673bounds : List (ℕ × ℕ) := [(4424,721),(4524,739),(4640,755),(4772,775),(4912,797),(5048,820),(5200,843),(5368,867),(5448,880),(5492,885),(5548,892),(5588,895),(5616,901),(5720,912),(5820,929),(5940,945),(6048,965),(6180,983),(6316,1004),(6480,1026),(6648,1053),(6852,1080),(7016,1107)]
def c673tree : CapTree := (.slab .leaf .leaf)
theorem c673 : PaidIndex 24 673 := by
  have sub : c673bounds ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : c673bounds.Sublist Caps73u4.bounds)
  exact c673tree.paid (domain := p73.wheel) (blocks := c673bounds) (fun c h => Caps73u4.sound c (sub h)) 24 673 (by decide +kernel)
def c674bounds : List (ℕ × ℕ) := [(4334,702),(4470,726),(4640,749),(4806,777),(5004,805),(5238,838),(5348,855),(5416,864),(5466,871),(5622,891),(5768,916),(5958,940),(6182,971),(6432,1007),(6692,1048),(6792,1063)]
def c674tree : CapTree := (.slab .leaf .leaf)
theorem c674 : PaidIndex 24 674 := by
  have sub : c674bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c674bounds.Sublist Caps73u1.bounds)
  exact c674tree.paid (domain := p73.wheel) (blocks := c674bounds) (fun c h => Caps73u1.sound c (sub h)) 24 674 (by decide +kernel)
def c675bounds : List (ℕ × ℕ) := [(4176,681),(4326,700),(4458,725),(4632,747),(4806,777),(5010,806),(5184,830),(5250,839),(5286,846),(5396,862),(5546,880),(5720,905),(5900,933),(6102,963),(6346,996),(6579,1033)]
def c675tree : CapTree := (.slab .leaf .leaf)
theorem c675 : PaidIndex 24 675 := by
  have sub : c675bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c675bounds.Sublist Caps73u1.bounds)
  exact c675tree.paid (domain := p73.wheel) (blocks := c675bounds) (fun c h => Caps73u1.sound c (sub h)) 24 675 (by decide +kernel)
def c676bounds : List (ℕ × ℕ) := [(3966,647),(3972,649),(3976,651),(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5190,832),(5312,851),(5466,871),(5664,896),(5880,929),(6114,964),(6372,1000)]
def c676tree : CapTree := .leaf
theorem c676 : PaidIndex 24 676 := by
  have sub : c676bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c676bounds.Sublist Caps73u1.bounds)
  exact c676tree.paid (domain := p73.wheel) (blocks := c676bounds) (fun c h => Caps73u1.sound c (sub h)) 24 676 (by decide +kernel)
def c677bounds : List (ℕ × ℕ) := [(3862,630),(3894,635),(3924,641),(3962,646),(3995,652),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5880,929),(6152,968),(6172,969)]
def c677tree : CapTree := .leaf
theorem c677 : PaidIndex 24 677 := by
  have sub : c677bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c677bounds.Sublist Caps73u1.bounds)
  exact c677tree.paid (domain := p73.wheel) (blocks := c677bounds) (fun c h => Caps73u1.sound c (sub h)) 24 677 (by decide +kernel)
def c678bounds : List (ℕ × ℕ) := [(3840,628),(3972,649),(4112,672),(4302,696),(4494,728),(4714,760),(4728,764),(4783,773),(4822,779),(4944,794),(5068,814),(5222,835),(5370,860),(5592,885),(5808,921),(5978,946)]
def c678tree : CapTree := (.slab .leaf .leaf)
theorem c678 : PaidIndex 24 678 := by
  have sub : c678bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c678bounds.Sublist Caps73u1.bounds)
  exact c678tree.paid (domain := p73.wheel) (blocks := c678bounds) (fun c h => Caps73u1.sound c (sub h)) 24 678 (by decide +kernel)
def c679bounds : List (ℕ × ℕ) := [(3710,610),(3840,628),(3972,649),(4112,672),(4302,696),(4494,728),(4580,740),(4636,748),(4656,754),(4742,767),(4842,781),(4958,798),(5090,817),(5250,839),(5424,865),(5646,894),(5790,917)]
def c679tree : CapTree := (.slab .leaf .leaf)
theorem c679 : PaidIndex 24 679 := by
  have sub : c679bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c679bounds.Sublist Caps73u1.bounds)
  exact c679tree.paid (domain := p73.wheel) (blocks := c679bounds) (fun c h => Caps73u1.sound c (sub h)) 24 679 (by decide +kernel)
def c680bounds : List (ℕ × ℕ) := [(3586,593),(3704,609),(3842,629),(3995,652),(4164,678),(4360,707),(4430,719),(4495,729),(4508,732),(4622,744),(4720,763),(4838,780),(4960,799),(5112,819),(5280,844),(5468,872),(5608,888)]
def c680tree : CapTree := (.slab .leaf .leaf)
theorem c680 : PaidIndex 24 680 := by
  have sub : c680bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c680bounds.Sublist Caps73u1.bounds)
  exact c680tree.paid (domain := p73.wheel) (blocks := c680bounds) (fun c h => Caps73u1.sound c (sub h)) 24 680 (by decide +kernel)
def c681bounds : List (ℕ × ℕ) := [(3510,578),(3632,598),(3782,619),(3960,645),(4142,675),(4330,701),(4356,706),(4357,707),(4427,717),(4542,735),(4656,754),(4790,773),(4946,795),(5124,821),(5310,850),(5431,867)]
def c681tree : CapTree := (.slab .leaf .leaf)
theorem c681 : PaidIndex 24 681 := by
  have sub : c681bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c681bounds.Sublist Caps73u1.bounds)
  exact c681tree.paid (domain := p73.wheel) (blocks := c681bounds) (fun c h => Caps73u1.sound c (sub h)) 24 681 (by decide +kernel)
def c682bounds : List (ℕ × ℕ) := [(3376,562),(3504,577),(3638,599),(3792,622),(3970,648),(4164,678),(4176,681),(4224,686),(4276,694),(4382,711),(4496,729),(4632,747),(4772,770),(4928,793),(5112,819),(5261,841)]
def c682tree : CapTree := (.slab .leaf .leaf)
theorem c682 : PaidIndex 24 682 := by
  have sub : c682bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c682bounds.Sublist Caps73u1.bounds)
  exact c682tree.paid (domain := p73.wheel) (blocks := c682bounds) (fun c h => Caps73u1.sound c (sub h)) 24 682 (by decide +kernel)
def c683bounds : List (ℕ × ℕ) := [(3290,548),(3394,564),(3520,582),(3668,604),(3842,629),(4032,659),(4052,663),(4095,670),(4160,677),(4298,695),(4427,717),(4570,739),(4720,763),(4896,788),(5095,818)]
def c683tree : CapTree := (.slab .leaf .leaf)
theorem c683 : PaidIndex 24 683 := by
  have sub : c683bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c683bounds.Sublist Caps73u1.bounds)
  exact c683tree.paid (domain := p73.wheel) (blocks := c683bounds) (fun c h => Caps73u1.sound c (sub h)) 24 683 (by decide +kernel)
def c684bounds : List (ℕ × ℕ) := [(3180,531),(3282,546),(3390,563),(3520,582),(3668,604),(3842,629),(3932,642),(3969,648),(4016,656),(4106,671),(4224,686),(4346,705),(4470,726),(4628,746),(4790,773),(4935,794)]
def c684tree : CapTree := (.slab .leaf .leaf)
theorem c684 : PaidIndex 24 684 := by
  have sub : c684bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c684bounds.Sublist Caps73u1.bounds)
  exact c684tree.paid (domain := p73.wheel) (blocks := c684bounds) (fun c h => Caps73u1.sound c (sub h)) 24 684 (by decide +kernel)
def c685bounds : List (ℕ × ℕ) := [(3150,524),(3246,541),(3348,558),(3462,575),(3618,595),(3792,622),(3848,630),(3882,633),(3972,649),(4060,664),(4170,679),(4308,697),(4436,720),(4606,742),(4772,770),(4780,772)]
def c685tree : CapTree := (.slab .leaf .leaf)
theorem c685 : PaidIndex 24 685 := by
  have sub : c685bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c685bounds.Sublist Caps73u1.bounds)
  exact c685tree.paid (domain := p73.wheel) (blocks := c685bounds) (fun c h => Caps73u1.sound c (sub h)) 24 685 (by decide +kernel)
def c686bounds : List (ℕ × ℕ) := [(3108,516),(3204,534),(3320,550),(3438,570),(3576,591),(3744,614),(3788,621),(3804,624),(3894,635),(3976,651),(4066,665),(4172,680),(4310,698),(4436,720),(4606,742),(4704,758)]
def c686tree : CapTree := (.slab .leaf .leaf)
theorem c686 : PaidIndex 24 686 := by
  have sub : c686bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c686bounds.Sublist Caps73u1.bounds)
  exact c686tree.paid (domain := p73.wheel) (blocks := c686bounds) (fun c h => Caps73u1.sound c (sub h)) 24 686 (by decide +kernel)
def c687bounds : List (ℕ × ℕ) := [(2940,490),(2960,494),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4630,747)]
def c687tree : CapTree := .leaf
theorem c687 : PaidIndex 24 687 := by
  have sub : c687bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c687bounds.Sublist Caps73u1.bounds)
  exact c687tree.paid (domain := p73.wheel) (blocks := c687bounds) (fun c h => Caps73u1.sound c (sub h)) 24 687 (by decide +kernel)
def c688bounds : List (ℕ × ℕ) := [(2928,488),(3034,506),(3150,524),(3276,544),(3410,566),(3566,589),(3616,595),(3638,599),(3714,611),(3804,624),(3916,639),(4026,658),(4160,677),(4314,699),(4458,725),(4484,728)]
def c688tree : CapTree := (.slab .leaf .leaf)
theorem c688 : PaidIndex 24 688 := by
  have sub : c688bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c688bounds.Sublist Caps73u1.bounds)
  exact c688tree.paid (domain := p73.wheel) (blocks := c688bounds) (fun c h => Caps73u1.sound c (sub h)) 24 688 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨665, c665⟩,⟨666, c666⟩,⟨667, c667⟩,⟨668, c668⟩,⟨669, c669⟩,⟨670, c670⟩,⟨671, c671⟩,⟨672, c672⟩,⟨673, c673⟩,⟨674, c674⟩,⟨675, c675⟩,⟨676, c676⟩,⟨677, c677⟩,⟨678, c678⟩,⟨679, c679⟩,⟨680, c680⟩,⟨681, c681⟩,⟨682, c682⟩,⟨683, c683⟩,⟨684, c684⟩,⟨685, c685⟩,⟨686, c686⟩,⟨687, c687⟩,⟨688, c688⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c689bounds : List (ℕ × ℕ) := [(2828,476),(2940,490),(3056,509),(3170,530),(3312,549),(3456,573),(3458,574),(3505,578),(3526,583),(3618,595),(3710,610),(3820,626),(3946,644),(4066,665),(4224,686),(4343,704)]
def c689tree : CapTree := (.slab .leaf .leaf)
theorem c689 : PaidIndex 24 689 := by
  have sub : c689bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c689bounds.Sublist Caps73u1.bounds)
  exact c689tree.paid (domain := p73.wheel) (blocks := c689bounds) (fun c h => Caps73u1.sound c (sub h)) 24 689 (by decide +kernel)
def c690bounds : List (ℕ × ℕ) := [(2746,463),(2840,478),(2960,494),(3102,515),(3240,540),(3347,556),(3394,564),(3398,565),(3410,566),(3504,577),(3586,593),(3684,607),(3796,623),(3932,642),(4066,665),(4207,685)]
def c690tree : CapTree := (.slab .leaf .leaf)
theorem c690 : PaidIndex 24 690 := by
  have sub : c690bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c690bounds.Sublist Caps73u1.bounds)
  exact c690tree.paid (domain := p73.wheel) (blocks := c690bounds) (fun c h => Caps73u1.sound c (sub h)) 24 690 (by decide +kernel)
def c691bounds : List (ℕ × ℕ) := [(2598,440),(2604,442),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472),(2840,478),(2882,483),(2946,491),(3002,502),(3072,511),(3140,523),(3210,535),(3282,546),(3354,559),(3444,571),(3546,586),(3668,604),(3812,625),(3972,649),(4074,667)]
def c691tree : CapTree := .leaf
theorem c691 : PaidIndex 24 691 := by
  have sub : c691bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c691bounds.Sublist Caps73u1.bounds)
  exact c691tree.paid (domain := p73.wheel) (blocks := c691bounds) (fun c h => Caps73u1.sound c (sub h)) 24 691 (by decide +kernel)
def c692bounds : List (ℕ × ℕ) := [(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(3946,644)]
def c692tree : CapTree := .leaf
theorem c692 : PaidIndex 24 692 := by
  have sub : c692bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c692bounds.Sublist Caps73u1.bounds)
  exact c692tree.paid (domain := p73.wheel) (blocks := c692bounds) (fun c h => Caps73u1.sound c (sub h)) 24 692 (by decide +kernel)
def c693bounds : List (ℕ × ℕ) := [(2462,416),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3822,627)]
def c693tree : CapTree := .leaf
theorem c693 : PaidIndex 24 693 := by
  have sub : c693bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c693bounds.Sublist Caps73u1.bounds)
  exact c693tree.paid (domain := p73.wheel) (blocks := c693bounds) (fun c h => Caps73u1.sound c (sub h)) 24 693 (by decide +kernel)
def c694bounds : List (ℕ × ℕ) := [(2376,403),(2390,406),(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3702,609)]
def c694tree : CapTree := .leaf
theorem c694 : PaidIndex 24 694 := by
  have sub : c694bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c694bounds.Sublist Caps73u1.bounds)
  exact c694tree.paid (domain := p73.wheel) (blocks := c694bounds) (fun c h => Caps73u1.sound c (sub h)) 24 694 (by decide +kernel)
def c695bounds : List (ℕ × ℕ) := [(2318,393),(2336,397),(2366,401),(2390,406),(2436,410),(2476,418),(2496,425),(2526,428),(2556,433),(2590,438),(2618,444),(2646,449),(2686,454),(2736,461),(2792,469),(2846,479),(2928,488),(3002,502),(3102,515),(3182,532),(3282,546),(3390,563),(3518,581),(3586,593)]
def c695tree : CapTree := .leaf
theorem c695 : PaidIndex 24 695 := by
  have sub : c695bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c695bounds.Sublist Caps73u1.bounds)
  exact c695tree.paid (domain := p73.wheel) (blocks := c695bounds) (fun c h => Caps73u1.sound c (sub h)) 24 695 (by decide +kernel)
def c696bounds : List (ℕ × ℕ) := [(2238,382),(2256,385),(2284,388),(2318,393),(2352,399),(2386,405),(2440,411),(2483,420),(2506,427),(2536,431),(2586,437),(2630,445),(2680,453),(2736,461),(2802,471),(2880,482),(2982,496),(3086,513),(3180,531),(3290,548),(3410,566),(3473,576)]
def c696tree : CapTree := .leaf
theorem c696 : PaidIndex 24 696 := by
  have sub : c696bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c696bounds.Sublist Caps73u1.bounds)
  exact c696tree.paid (domain := p73.wheel) (blocks := c696bounds) (fun c h => Caps73u1.sound c (sub h)) 24 696 (by decide +kernel)
def c697bounds : List (ℕ × ℕ) := [(2226,381),(2322,394),(2440,411),(2552,432),(2674,452),(2694,456),(2734,461),(2750,464),(2816,473),(2906,485),(2994,500),(3102,515),(3204,534),(3332,552),(3364,561)]
def c697tree : CapTree := (.slab .leaf .leaf)
theorem c697 : PaidIndex 24 697 := by
  have sub : c697bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c697bounds.Sublist Caps73u1.bounds)
  exact c697tree.paid (domain := p73.wheel) (blocks := c697bounds) (fun c h => Caps73u1.sound c (sub h)) 24 697 (by decide +kernel)
def c698bounds : List (ℕ × ℕ) := [(2160,371),(2252,384),(2360,400),(2480,419),(2598,440),(2618,444),(2650,450),(2674,452),(2740,462),(2820,474),(2924,487),(3024,505),(3140,523),(3258,542)]
def c698tree : CapTree := (.slab .leaf .leaf)
theorem c698 : PaidIndex 24 698 := by
  have sub : c698bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c698bounds.Sublist Caps73u1.bounds)
  exact c698tree.paid (domain := p73.wheel) (blocks := c698bounds) (fun c h => Caps73u1.sound c (sub h)) 24 698 (by decide +kernel)
def c699bounds : List (ℕ × ℕ) := [(2100,362),(2186,375),(2296,390),(2436,410),(2556,433),(2568,435),(2569,436),(2618,444),(2690,455),(2780,468),(2882,483),(3000,501),(3136,522),(3156,527)]
def c699tree : CapTree := (.slab .leaf .leaf)
theorem c699 : PaidIndex 24 699 := by
  have sub : c699bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c699bounds.Sublist Caps73u1.bounds)
  exact c699tree.paid (domain := p73.wheel) (blocks := c699bounds) (fun c h => Caps73u1.sound c (sub h)) 24 699 (by decide +kernel)
def c700bounds : List (ℕ × ℕ) := [(2024,353),(2102,363),(2194,377),(2318,393),(2456,415),(2483,420),(2490,423),(2556,433),(2636,446),(2722,460),(2826,475),(2952,493),(3057,510)]
def c700tree : CapTree := (.slab .leaf .leaf)
theorem c700 : PaidIndex 24 700 := by
  have sub : c700bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c700bounds.Sublist Caps73u1.bounds)
  exact c700tree.paid (domain := p73.wheel) (blocks := c700bounds) (fun c h => Caps73u1.sound c (sub h)) 24 700 (by decide +kernel)
def c701bounds : List (ℕ × ℕ) := [(1994,347),(2060,357),(2148,369),(2256,385),(2380,404),(2414,409),(2454,414),(2526,428),(2598,440),(2680,453),(2774,467),(2892,484),(2960,494)]
def c701tree : CapTree := (.slab .leaf .leaf)
theorem c701 : PaidIndex 24 701 := by
  have sub : c701bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c701bounds.Sublist Caps73u1.bounds)
  exact c701tree.paid (domain := p73.wheel) (blocks := c701bounds) (fun c h => Caps73u1.sound c (sub h)) 24 701 (by decide +kernel)
def c702bounds : List (ℕ × ℕ) := [(1922,334),(1936,336),(1956,339),(1966,342),(1982,344),(1994,347),(2004,349),(2016,351),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363),(2136,368),(2178,374),(2226,381),(2296,390),(2370,402),(2456,415),(2532,430),(2614,443),(2712,458),(2826,475),(2914,487)]
def c702tree : CapTree := .leaf
theorem c702 : PaidIndex 24 702 := by
  have sub : c702bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c702bounds.Sublist Caps73u1.bounds)
  exact c702tree.paid (domain := p73.wheel) (blocks := c702bounds) (fun c h => Caps73u1.sound c (sub h)) 24 702 (by decide +kernel)
def c703bounds : List (ℕ × ℕ) := [(1902,333),(1966,342),(2034,354),(2126,366),(2246,383),(2336,397),(2340,398),(2430,409),(2502,426),(2590,438),(2686,454),(2798,470),(2867,480)]
def c703tree : CapTree := (.slab .leaf .leaf)
theorem c703 : PaidIndex 24 703 := by
  have sub : c703bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c703bounds.Sublist Caps73u1.bounds)
  exact c703tree.paid (domain := p73.wheel) (blocks := c703bounds) (fun c h => Caps73u1.sound c (sub h)) 24 703 (by decide +kernel)
def c704bounds : List (ℕ × ℕ) := [(1854,324),(1922,334),(1992,346),(2072,359),(2172,373),(2256,385),(2269,387),(2326,395),(2406,407),(2484,422),(2568,435),(2650,450),(2750,464),(2777,468)]
def c704tree : CapTree := (.slab .leaf .leaf)
theorem c704 : PaidIndex 24 704 := by
  have sub : c704bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c704bounds.Sublist Caps73u1.bounds)
  exact c704tree.paid (domain := p73.wheel) (blocks := c704bounds) (fun c h => Caps73u1.sound c (sub h)) 24 704 (by decide +kernel)
def c705bounds : List (ℕ × ℕ) := [(1806,315),(1872,326),(1944,338),(2016,351),(2116,364),(2178,374),(2199,379),(2238,382),(2318,393),(2406,407),(2484,422),(2582,436),(2680,453),(2690,455)]
def c705tree : CapTree := (.slab .leaf .leaf)
theorem c705 : PaidIndex 24 705 := by
  have sub : c705bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c705bounds.Sublist Caps73u1.bounds)
  exact c705tree.paid (domain := p73.wheel) (blocks := c705bounds) (fun c h => Caps73u1.sound c (sub h)) 24 705 (by decide +kernel)
def c706bounds : List (ℕ × ℕ) := [(1750,305),(1812,316),(1876,327),(1944,338),(2016,351),(2102,363),(2116,364),(2132,367),(2148,369),(2194,377),(2256,385),(2330,396),(2430,409),(2506,427),(2598,440),(2605,443)]
def c706tree : CapTree := (.slab .leaf .leaf)
theorem c706 : PaidIndex 24 706 := by
  have sub : c706bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c706bounds.Sublist Caps73u1.bounds)
  exact c706tree.paid (domain := p73.wheel) (blocks := c706bounds) (fun c h => Caps73u1.sound c (sub h)) 24 706 (by decide +kernel)
def c707bounds : List (ℕ × ℕ) := [(1696,297),(1760,307),(1820,318),(1890,329),(1966,342),(2020,352),(2036,355),(2064,358),(2067,359),(2102,363),(2154,370),(2202,379),(2274,387),(2360,400),(2456,415),(2524,428)]
def c707tree : CapTree := (.slab .leaf .leaf)
theorem c707 : PaidIndex 24 707 := by
  have sub : c707bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c707bounds.Sublist Caps73u1.bounds)
  exact c707tree.paid (domain := p73.wheel) (blocks := c707bounds) (fun c h => Caps73u1.sound c (sub h)) 24 707 (by decide +kernel)
def c708bounds : List (ℕ × ℕ) := [(1650,289),(1722,300),(1784,313),(1854,324),(1940,337),(1970,343),(2000,348),(2004,349),(2034,354),(2076,360),(2132,367),(2194,377),(2284,388),(2380,404),(2444,412)]
def c708tree : CapTree := (.slab .leaf .leaf)
theorem c708 : PaidIndex 24 708 := by
  have sub : c708bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c708bounds.Sublist Caps73u1.bounds)
  exact c708tree.paid (domain := p73.wheel) (blocks := c708bounds) (fun c h => Caps73u1.sound c (sub h)) 24 708 (by decide +kernel)
def c709bounds : List (ℕ × ℕ) := [(1584,281),(1636,288),(1696,297),(1764,308),(1830,321),(1902,333),(1940,337),(1942,338),(1970,343),(2004,349),(2036,355),(2076,360),(2132,367),(2194,377),(2284,388),(2367,402)]
def c709tree : CapTree := (.slab .leaf .leaf)
theorem c709 : PaidIndex 24 709 := by
  have sub : c709bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c709bounds.Sublist Caps73u1.bounds)
  exact c709tree.paid (domain := p73.wheel) (blocks := c709bounds) (fun c h => Caps73u1.sound c (sub h)) 24 709 (by decide +kernel)
def c710bounds : List (ℕ × ℕ) := [(1542,273),(1584,281),(1650,289),(1726,301),(1806,315),(1854,324),(1883,329),(1890,329),(1932,335),(1970,343),(2004,349),(2050,356),(2116,364),(2186,375),(2284,388),(2293,390)]
def c710tree : CapTree := (.slab .leaf .leaf)
theorem c710 : PaidIndex 24 710 := by
  have sub : c710bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c710bounds.Sublist Caps73u1.bounds)
  exact c710tree.paid (domain := p73.wheel) (blocks := c710bounds) (fun c h => Caps73u1.sound c (sub h)) 24 710 (by decide +kernel)
def c711bounds : List (ℕ × ℕ) := [(1490,260),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1772,310),(1812,316),(1854,324),(1896,331),(1956,339),(2004,349),(2064,358),(2148,369),(2221,381)]
def c711tree : CapTree := .leaf
theorem c711 : PaidIndex 24 711 := by
  have sub : c711bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c711bounds.Sublist Caps73u1.bounds)
  exact c711tree.paid (domain := p73.wheel) (blocks := c711bounds) (fun c h => Caps73u1.sound c (sub h)) 24 711 (by decide +kernel)
def c712bounds : List (ℕ × ℕ) := [(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2151,370)]
def c712tree : CapTree := .leaf
theorem c712 : PaidIndex 24 712 := by
  have sub : c712bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c712bounds.Sublist Caps73u1.bounds)
  exact c712tree.paid (domain := p73.wheel) (blocks := c712bounds) (fun c h => Caps73u1.sound c (sub h)) 24 712 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨689, c689⟩,⟨690, c690⟩,⟨691, c691⟩,⟨692, c692⟩,⟨693, c693⟩,⟨694, c694⟩,⟨695, c695⟩,⟨696, c696⟩,⟨697, c697⟩,⟨698, c698⟩,⟨699, c699⟩,⟨700, c700⟩,⟨701, c701⟩,⟨702, c702⟩,⟨703, c703⟩,⟨704, c704⟩,⟨705, c705⟩,⟨706, c706⟩,⟨707, c707⟩,⟨708, c708⟩,⟨709, c709⟩,⟨710, c710⟩,⟨711, c711⟩,⟨712, c712⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c713bounds : List (ℕ × ℕ) := [(1404,245),(1442,251),(1482,258),(1526,265),(1542,273),(1562,276),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2083,361)]
def c713tree : CapTree := .leaf
theorem c713 : PaidIndex 24 713 := by
  have sub : c713bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c713bounds.Sublist Caps73u1.bounds)
  exact c713tree.paid (domain := p73.wheel) (blocks := c713bounds) (fun c h => Caps73u1.sound c (sub h)) 24 713 (by decide +kernel)
def c714bounds : List (ℕ × ℕ) := [(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2018,352)]
def c714tree : CapTree := .leaf
theorem c714 : PaidIndex 24 714 := by
  have sub : c714bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c714bounds.Sublist Caps73u1.bounds)
  exact c714tree.paid (domain := p73.wheel) (blocks := c714bounds) (fun c h => Caps73u1.sound c (sub h)) 24 714 (by decide +kernel)
def c715bounds : List (ℕ × ℕ) := [(1322,231),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1955,339)]
def c715tree : CapTree := .leaf
theorem c715 : PaidIndex 24 715 := by
  have sub : c715bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c715bounds.Sublist Caps73u1.bounds)
  exact c715tree.paid (domain := p73.wheel) (blocks := c715bounds) (fun c h => Caps73u1.sound c (sub h)) 24 715 (by decide +kernel)
def c716bounds : List (ℕ × ℕ) := [(1278,224),(1314,229),(1356,236),(1392,243),(1436,250),(1482,258),(1530,266),(1552,275),(1572,279),(1590,282),(1610,285),(1650,289),(1692,296),(1742,304),(1784,313),(1828,320),(1882,328),(1893,331)]
def c716tree : CapTree := .leaf
theorem c716 : PaidIndex 24 716 := by
  have sub : c716bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c716bounds.Sublist Caps73u1.bounds)
  exact c716tree.paid (domain := p73.wheel) (blocks := c716bounds) (fun c h => Caps73u1.sound c (sub h)) 24 716 (by decide +kernel)
def c717bounds : List (ℕ × ℕ) := [(1262,221),(1302,227),(1344,234),(1376,241),(1412,247),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1650,289),(1692,296),(1742,304),(1784,313),(1830,321),(1834,323)]
def c717tree : CapTree := .leaf
theorem c717 : PaidIndex 24 717 := by
  have sub : c717bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c717bounds.Sublist Caps73u1.bounds)
  exact c717tree.paid (domain := p73.wheel) (blocks := c717bounds) (fun c h => Caps73u1.sound c (sub h)) 24 717 (by decide +kernel)
def c718bounds : List (ℕ × ℕ) := [(1238,218),(1268,223),(1304,228),(1346,235),(1386,242),(1430,249),(1476,257),(1530,266),(1552,275),(1572,279),(1602,283),(1636,288),(1682,294),(1734,303),(1782,312),(1805,315)]
def c718tree : CapTree := .leaf
theorem c718 : PaidIndex 24 718 := by
  have sub : c718bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c718bounds.Sublist Caps73u1.bounds)
  exact c718tree.paid (domain := p73.wheel) (blocks := c718bounds) (fun c h => Caps73u1.sound c (sub h)) 24 718 (by decide +kernel)
def c719bounds : List (ℕ × ℕ) := [(1202,212),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1488,259),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1756,306),(1776,311)]
def c719tree : CapTree := .leaf
theorem c719 : PaidIndex 24 719 := by
  have sub : c719bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c719bounds.Sublist Caps73u1.bounds)
  exact c719tree.paid (domain := p73.wheel) (blocks := c719bounds) (fun c h => Caps73u1.sound c (sub h)) 24 719 (by decide +kernel)
def c720bounds : List (ℕ × ℕ) := [(1172,206),(1200,211),(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1436,250),(1488,259),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1720,300)]
def c720tree : CapTree := .leaf
theorem c720 : PaidIndex 24 720 := by
  have sub : c720bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c720bounds.Sublist Caps73u1.bounds)
  exact c720tree.paid (domain := p73.wheel) (blocks := c720bounds) (fun c h => Caps73u1.sound c (sub h)) 24 720 (by decide +kernel)
def c721bounds : List (ℕ × ℕ) := [(1130,200),(1152,204),(1186,208),(1218,214),(1254,220),(1302,227),(1346,235),(1392,243),(1448,252),(1500,262),(1535,267),(1568,278),(1606,284),(1652,290),(1666,292)]
def c721tree : CapTree := .leaf
theorem c721 : PaidIndex 24 721 := by
  have sub : c721bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c721bounds.Sublist Caps73u1.bounds)
  exact c721tree.paid (domain := p73.wheel) (blocks := c721bounds) (fun c h => Caps73u1.sound c (sub h)) 24 721 (by decide +kernel)
def c722bounds : List (ℕ × ℕ) := [(1098,194),(1122,198),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1430,249),(1488,259),(1535,267),(1568,278),(1606,284),(1614,286)]
def c722tree : CapTree := .leaf
theorem c722 : PaidIndex 24 722 := by
  have sub : c722bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c722bounds.Sublist Caps73u1.bounds)
  exact c722tree.paid (domain := p73.wheel) (blocks := c722bounds) (fun c h => Caps73u1.sound c (sub h)) 24 722 (by decide +kernel)
def c723bounds : List (ℕ × ℕ) := [(1068,189),(1092,193),(1122,198),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1362,237),(1412,247),(1470,256),(1530,266),(1563,277)]
def c723tree : CapTree := .leaf
theorem c723 : PaidIndex 24 723 := by
  have sub : c723bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c723bounds.Sublist Caps73u1.bounds)
  exact c723tree.paid (domain := p73.wheel) (blocks := c723bounds) (fun c h => Caps73u1.sound c (sub h)) 24 723 (by decide +kernel)
def c724bounds : List (ℕ × ℕ) := [(1026,184),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1514,265)]
def c724tree : CapTree := .leaf
theorem c724 : PaidIndex 24 724 := by
  have sub : c724bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c724bounds.Sublist Caps73u1.bounds)
  exact c724tree.paid (domain := p73.wheel) (blocks := c724bounds) (fun c h => Caps73u1.sound c (sub h)) 24 724 (by decide +kernel)
def c725bounds : List (ℕ × ℕ) := [(998,178),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1466,256)]
def c725tree : CapTree := .leaf
theorem c725 : PaidIndex 24 725 := by
  have sub : c725bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c725bounds.Sublist Caps73u1.bounds)
  exact c725tree.paid (domain := p73.wheel) (blocks := c725bounds) (fun c h => Caps73u1.sound c (sub h)) 24 725 (by decide +kernel)
def c726bounds : List (ℕ × ℕ) := [(968,173),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1110,196),(1136,202),(1180,207),(1220,215),(1266,222),(1320,230),(1370,240),(1420,248)]
def c726tree : CapTree := .leaf
theorem c726 : PaidIndex 24 726 := by
  have sub : c726bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c726bounds.Sublist Caps73u1.bounds)
  exact c726tree.paid (domain := p73.wheel) (blocks := c726bounds) (fun c h => Caps73u1.sound c (sub h)) 24 726 (by decide +kernel)
def c727bounds : List (ℕ × ℕ) := [(936,168),(960,171),(980,175),(1008,179),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1232,217),(1284,225),(1344,234),(1376,241)]
def c727tree : CapTree := .leaf
theorem c727 : PaidIndex 24 727 := by
  have sub : c727bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c727bounds.Sublist Caps73u1.bounds)
  exact c727tree.paid (domain := p73.wheel) (blocks := c727bounds) (fun c h => Caps73u1.sound c (sub h)) 24 727 (by decide +kernel)
def c728bounds : List (ℕ × ℕ) := [(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1332,232)]
def c728tree : CapTree := .leaf
theorem c728 : PaidIndex 24 728 := by
  have sub : c728bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c728bounds.Sublist Caps73u1.bounds)
  exact c728tree.paid (domain := p73.wheel) (blocks := c728bounds) (fun c h => Caps73u1.sound c (sub h)) 24 728 (by decide +kernel)
def c729bounds : List (ℕ × ℕ) := [(876,159),(890,161),(902,163),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1124,199),(1172,206),(1220,215),(1278,224),(1291,227)]
def c729tree : CapTree := .leaf
theorem c729 : PaidIndex 24 729 := by
  have sub : c729bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c729bounds.Sublist Caps73u1.bounds)
  exact c729tree.paid (domain := p73.wheel) (blocks := c729bounds) (fun c h => Caps73u1.sound c (sub h)) 24 729 (by decide +kernel)
def c730bounds : List (ℕ × ℕ) := [(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1186,208),(1238,218),(1250,220)]
def c730tree : CapTree := .leaf
theorem c730 : PaidIndex 24 730 := by
  have sub : c730bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c730bounds.Sublist Caps73u1.bounds)
  exact c730tree.paid (domain := p73.wheel) (blocks := c730bounds) (fun c h => Caps73u1.sound c (sub h)) 24 730 (by decide +kernel)
def c731bounds : List (ℕ × ℕ) := [(838,152),(852,155),(872,158),(890,161),(912,165),(942,169),(976,174),(1016,181),(1056,188),(1106,195),(1164,205),(1211,213)]
def c731tree : CapTree := .leaf
theorem c731 : PaidIndex 24 731 := by
  have sub : c731bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c731bounds.Sublist Caps73u1.bounds)
  exact c731tree.paid (domain := p73.wheel) (blocks := c731bounds) (fun c h => Caps73u1.sound c (sub h)) 24 731 (by decide +kernel)
def c732bounds : List (ℕ × ℕ) := [(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1173,207)]
def c732tree : CapTree := .leaf
theorem c732 : PaidIndex 24 732 := by
  have sub : c732bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c732bounds.Sublist Caps73u1.bounds)
  exact c732tree.paid (domain := p73.wheel) (blocks := c732bounds) (fun c h => Caps73u1.sound c (sub h)) 24 732 (by decide +kernel)
def c733bounds : List (ℕ × ℕ) := [(800,145),(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1136,202)]
def c733tree : CapTree := .leaf
theorem c733 : PaidIndex 24 733 := by
  have sub : c733bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c733bounds.Sublist Caps73u1.bounds)
  exact c733tree.paid (domain := p73.wheel) (blocks := c733bounds) (fun c h => Caps73u1.sound c (sub h)) 24 733 (by decide +kernel)
def c734bounds : List (ℕ × ℕ) := [(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1118,198)]
def c734tree : CapTree := .leaf
theorem c734 : PaidIndex 24 734 := by
  have sub : c734bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c734bounds.Sublist Caps73u1.bounds)
  exact c734tree.paid (domain := p73.wheel) (blocks := c734bounds) (fun c h => Caps73u1.sound c (sub h)) 24 734 (by decide +kernel)
def c735bounds : List (ℕ × ℕ) := [(762,139),(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1100,195)]
def c735tree : CapTree := .leaf
theorem c735 : PaidIndex 24 735 := by
  have sub : c735bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c735bounds.Sublist Caps73u1.bounds)
  exact c735tree.paid (domain := p73.wheel) (blocks := c735bounds) (fun c h => Caps73u1.sound c (sub h)) 24 735 (by decide +kernel)
def c736bounds : List (ℕ × ℕ) := [(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1066,189)]
def c736tree : CapTree := .leaf
theorem c736 : PaidIndex 24 736 := by
  have sub : c736bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c736bounds.Sublist Caps73u1.bounds)
  exact c736tree.paid (domain := p73.wheel) (blocks := c736bounds) (fun c h => Caps73u1.sound c (sub h)) 24 736 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨713, c713⟩,⟨714, c714⟩,⟨715, c715⟩,⟨716, c716⟩,⟨717, c717⟩,⟨718, c718⟩,⟨719, c719⟩,⟨720, c720⟩,⟨721, c721⟩,⟨722, c722⟩,⟨723, c723⟩,⟨724, c724⟩,⟨725, c725⟩,⟨726, c726⟩,⟨727, c727⟩,⟨728, c728⟩,⟨729, c729⟩,⟨730, c730⟩,⟨731, c731⟩,⟨732, c732⟩,⟨733, c733⟩,⟨734, c734⟩,⟨735, c735⟩,⟨736, c736⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c737bounds : List (ℕ × ℕ) := [(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1032,185)]
def c737tree : CapTree := .leaf
theorem c737 : PaidIndex 24 737 := by
  have sub : c737bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c737bounds.Sublist Caps73u1.bounds)
  exact c737tree.paid (domain := p73.wheel) (blocks := c737bounds) (fun c h => Caps73u1.sound c (sub h)) 24 737 (by decide +kernel)
def c738bounds : List (ℕ × ℕ) := [(686,127),(692,128),(702,129),(708,130),(720,132),(732,134),(744,136),(756,138),(770,141),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(932,167),(968,173),(1000,179)]
def c738tree : CapTree := .leaf
theorem c738 : PaidIndex 24 738 := by
  have sub : c738bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c738bounds.Sublist Caps73u1.bounds)
  exact c738tree.paid (domain := p73.wheel) (blocks := c738bounds) (fun c h => Caps73u1.sound c (sub h)) 24 738 (by decide +kernel)
def c739bounds : List (ℕ × ℕ) := [(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(872,158),(902,163),(936,168),(968,173)]
def c739tree : CapTree := .leaf
theorem c739 : PaidIndex 24 739 := by
  have sub : c739bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c739bounds.Sublist Caps73u1.bounds)
  exact c739tree.paid (domain := p73.wheel) (blocks := c739bounds) (fun c h => Caps73u1.sound c (sub h)) 24 739 (by decide +kernel)
def c740bounds : List (ℕ × ℕ) := [(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(938,169)]
def c740tree : CapTree := .leaf
theorem c740 : PaidIndex 24 740 := by
  have sub : c740bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c740bounds.Sublist Caps73u1.bounds)
  exact c740tree.paid (domain := p73.wheel) (blocks := c740bounds) (fun c h => Caps73u1.sound c (sub h)) 24 740 (by decide +kernel)
def c741bounds : List (ℕ × ℕ) := [(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(908,164)]
def c741tree : CapTree := .leaf
theorem c741 : PaidIndex 24 741 := by
  have sub : c741bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps73u1.bounds)
  exact c741tree.paid (domain := p73.wheel) (blocks := c741bounds) (fun c h => Caps73u1.sound c (sub h)) 24 741 (by decide +kernel)
def c742bounds : List (ℕ × ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(744,136),(762,139),(788,143),(812,148),(838,152),(866,157),(880,160)]
def c742tree : CapTree := .leaf
theorem c742 : PaidIndex 24 742 := by
  have sub : c742bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps73u1.bounds)
  exact c742tree.paid (domain := p73.wheel) (blocks := c742bounds) (fun c h => Caps73u1.sound c (sub h)) 24 742 (by decide +kernel)
def c743bounds : List (ℕ × ℕ) := [(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(852,155)]
def c743tree : CapTree := .leaf
theorem c743 : PaidIndex 24 743 := by
  have sub : c743bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps73u1.bounds)
  exact c743tree.paid (domain := p73.wheel) (blocks := c743bounds) (fun c h => Caps73u1.sound c (sub h)) 24 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(634,117),(650,120),(662,123),(678,125),(692,128),(714,131),(738,135),(762,139),(792,144),(818,150),(825,151)]
def c744tree : CapTree := .leaf
theorem c744 : PaidIndex 24 744 := by
  have sub : c744bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps73u1.bounds)
  exact c744tree.paid (domain := p73.wheel) (blocks := c744bounds) (fun c h => Caps73u1.sound c (sub h)) 24 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(799,145)]
def c745tree : CapTree := .leaf
theorem c745 : PaidIndex 24 745 := by
  have sub : c745bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps73u1.bounds)
  exact c745tree.paid (domain := p73.wheel) (blocks := c745bounds) (fun c h => Caps73u1.sound c (sub h)) 24 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(546,102),(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(774,142)]
def c746tree : CapTree := .leaf
theorem c746 : PaidIndex 24 746 := by
  have sub : c746bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps73u1.bounds)
  exact c746tree.paid (domain := p73.wheel) (blocks := c746bounds) (fun c h => Caps73u1.sound c (sub h)) 24 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137)]
def c747tree : CapTree := .leaf
theorem c747 : PaidIndex 24 747 := by
  have sub : c747bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps73u1.bounds)
  exact c747tree.paid (domain := p73.wheel) (blocks := c747bounds) (fun c h => Caps73u1.sound c (sub h)) 24 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(726,133)]
def c748tree : CapTree := .leaf
theorem c748 : PaidIndex 24 748 := by
  have sub : c748bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps73u1.bounds)
  exact c748tree.paid (domain := p73.wheel) (blocks := c748bounds) (fun c h => Caps73u1.sound c (sub h)) 24 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(704,130)]
def c749tree : CapTree := .leaf
theorem c749 : PaidIndex 24 749 := by
  have sub : c749bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps73u1.bounds)
  exact c749tree.paid (domain := p73.wheel) (blocks := c749bounds) (fun c h => Caps73u1.sound c (sub h)) 24 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128)]
def c750tree : CapTree := .leaf
theorem c750 : PaidIndex 24 750 := by
  have sub : c750bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps73u1.bounds)
  exact c750tree.paid (domain := p73.wheel) (blocks := c750bounds) (fun c h => Caps73u1.sound c (sub h)) 24 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(681,127)]
def c751tree : CapTree := .leaf
theorem c751 : PaidIndex 24 751 := by
  have sub : c751bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps73u1.bounds)
  exact c751tree.paid (domain := p73.wheel) (blocks := c751bounds) (fun c h => Caps73u1.sound c (sub h)) 24 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(660,122)]
def c752tree : CapTree := .leaf
theorem c752 : PaidIndex 24 752 := by
  have sub : c752bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps73u1.bounds)
  exact c752tree.paid (domain := p73.wheel) (blocks := c752bounds) (fun c h => Caps73u1.sound c (sub h)) 24 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(639,118)]
def c753tree : CapTree := .leaf
theorem c753 : PaidIndex 24 753 := by
  have sub : c753bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps73u1.bounds)
  exact c753tree.paid (domain := p73.wheel) (blocks := c753bounds) (fun c h => Caps73u1.sound c (sub h)) 24 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(619,115)]
def c754tree : CapTree := .leaf
theorem c754 : PaidIndex 24 754 := by
  have sub : c754bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps73u1.bounds)
  exact c754tree.paid (domain := p73.wheel) (blocks := c754bounds) (fun c h => Caps73u1.sound c (sub h)) 24 754 (by decide +kernel)
def c755bounds : List (ℕ × ℕ) := [(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(600,112)]
def c755tree : CapTree := .leaf
theorem c755 : PaidIndex 24 755 := by
  have sub : c755bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps73u1.bounds)
  exact c755tree.paid (domain := p73.wheel) (blocks := c755bounds) (fun c h => Caps73u1.sound c (sub h)) 24 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(581,109)]
def c756tree : CapTree := .leaf
theorem c756 : PaidIndex 24 756 := by
  have sub : c756bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps73u1.bounds)
  exact c756tree.paid (domain := p73.wheel) (blocks := c756bounds) (fun c h => Caps73u1.sound c (sub h)) 24 756 (by decide +kernel)
def c757bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(563,106)]
def c757tree : CapTree := .leaf
theorem c757 : PaidIndex 24 757 := by
  have sub : c757bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps73u1.bounds)
  exact c757tree.paid (domain := p73.wheel) (blocks := c757bounds) (fun c h => Caps73u1.sound c (sub h)) 24 757 (by decide +kernel)
def c758bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(545,102)]
def c758tree : CapTree := .leaf
theorem c758 : PaidIndex 24 758 := by
  have sub : c758bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps73u1.bounds)
  exact c758tree.paid (domain := p73.wheel) (blocks := c758bounds) (fun c h => Caps73u1.sound c (sub h)) 24 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(528,100)]
def c759tree : CapTree := .leaf
theorem c759 : PaidIndex 24 759 := by
  have sub : c759bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps73u1.bounds)
  exact c759tree.paid (domain := p73.wheel) (blocks := c759bounds) (fun c h => Caps73u1.sound c (sub h)) 24 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(511,97)]
def c760tree : CapTree := .leaf
theorem c760 : PaidIndex 24 760 := by
  have sub : c760bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps73u1.bounds)
  exact c760tree.paid (domain := p73.wheel) (blocks := c760bounds) (fun c h => Caps73u1.sound c (sub h)) 24 760 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨737, c737⟩,⟨738, c738⟩,⟨739, c739⟩,⟨740, c740⟩,⟨741, c741⟩,⟨742, c742⟩,⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩,⟨755, c755⟩,⟨756, c756⟩,⟨757, c757⟩,⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c761bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(495,94)]
def c761tree : CapTree := .leaf
theorem c761 : PaidIndex 24 761 := by
  have sub : c761bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps73u1.bounds)
  exact c761tree.paid (domain := p73.wheel) (blocks := c761bounds) (fun c h => Caps73u1.sound c (sub h)) 24 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(346,66),(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(480,91)]
def c762tree : CapTree := .leaf
theorem c762 : PaidIndex 24 762 := by
  have sub : c762bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps73u1.bounds)
  exact c762tree.paid (domain := p73.wheel) (blocks := c762bounds) (fun c h => Caps73u1.sound c (sub h)) 24 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(465,89)]
def c763tree : CapTree := .leaf
theorem c763 : PaidIndex 24 763 := by
  have sub : c763bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps73u1.bounds)
  exact c763tree.paid (domain := p73.wheel) (blocks := c763bounds) (fun c h => Caps73u1.sound c (sub h)) 24 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(324,63),(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(410,78),(422,80),(438,83),(450,86)]
def c764tree : CapTree := .leaf
theorem c764 : PaidIndex 24 764 := by
  have sub : c764bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps73u1.bounds)
  exact c764tree.paid (domain := p73.wheel) (blocks := c764bounds) (fun c h => Caps73u1.sound c (sub h)) 24 764 (by decide +kernel)
def c765bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(390,74),(398,77),(410,78),(426,81),(436,83)]
def c765tree : CapTree := .leaf
theorem c765 : PaidIndex 24 765 := by
  have sub : c765bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps73u1.bounds)
  exact c765tree.paid (domain := p73.wheel) (blocks := c765bounds) (fun c h => Caps73u1.sound c (sub h)) 24 765 (by decide +kernel)
def c766bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(392,75),(398,77),(420,79),(429,82)]
def c766tree : CapTree := .leaf
theorem c766 : PaidIndex 24 766 := by
  have sub : c766bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps73u1.bounds)
  exact c766tree.paid (domain := p73.wheel) (blocks := c766bounds) (fun c h => Caps73u1.sound c (sub h)) 24 766 (by decide +kernel)
def c767bounds : List (ℕ × ℕ) := [(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(420,79),(422,80)]
def c767tree : CapTree := .leaf
theorem c767 : PaidIndex 24 767 := by
  have sub : c767bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps73u1.bounds)
  exact c767tree.paid (domain := p73.wheel) (blocks := c767bounds) (fun c h => Caps73u1.sound c (sub h)) 24 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(409,78)]
def c768tree : CapTree := .leaf
theorem c768 : PaidIndex 24 768 := by
  have sub : c768bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps73u1.bounds)
  exact c768tree.paid (domain := p73.wheel) (blocks := c768bounds) (fun c h => Caps73u1.sound c (sub h)) 24 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(330,64),(346,66),(362,69),(378,72),(396,76)]
def c769tree : CapTree := .leaf
theorem c769 : PaidIndex 24 769 := by
  have sub : c769bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps73u1.bounds)
  exact c769tree.paid (domain := p73.wheel) (blocks := c769bounds) (fun c h => Caps73u1.sound c (sub h)) 24 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70),(384,74)]
def c770tree : CapTree := .leaf
theorem c770 : PaidIndex 24 770 := by
  have sub : c770bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps73u1.bounds)
  exact c770tree.paid (domain := p73.wheel) (blocks := c770bounds) (fun c h => Caps73u1.sound c (sub h)) 24 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71)]
def c771tree : CapTree := .leaf
theorem c771 : PaidIndex 24 771 := by
  have sub : c771bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps73u1.bounds)
  exact c771tree.paid (domain := p73.wheel) (blocks := c771bounds) (fun c h => Caps73u1.sound c (sub h)) 24 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(360,69)]
def c772tree : CapTree := .leaf
theorem c772 : PaidIndex 24 772 := by
  have sub : c772bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps73u1.bounds)
  exact c772tree.paid (domain := p73.wheel) (blocks := c772bounds) (fun c h => Caps73u1.sound c (sub h)) 24 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(349,67)]
def c773tree : CapTree := .leaf
theorem c773 : PaidIndex 24 773 := by
  have sub : c773bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps73u1.bounds)
  exact c773tree.paid (domain := p73.wheel) (blocks := c773bounds) (fun c h => Caps73u1.sound c (sub h)) 24 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(338,66)]
def c774tree : CapTree := .leaf
theorem c774 : PaidIndex 24 774 := by
  have sub : c774bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps73u1.bounds)
  exact c774tree.paid (domain := p73.wheel) (blocks := c774bounds) (fun c h => Caps73u1.sound c (sub h)) 24 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(327,64)]
def c775tree : CapTree := .leaf
theorem c775 : PaidIndex 24 775 := by
  have sub : c775bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps73u1.bounds)
  exact c775tree.paid (domain := p73.wheel) (blocks := c775bounds) (fun c h => Caps73u1.sound c (sub h)) 24 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(288,57),(304,60),(317,62)]
def c776tree : CapTree := .leaf
theorem c776 : PaidIndex 24 776 := by
  have sub : c776bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps73u1.bounds)
  exact c776tree.paid (domain := p73.wheel) (blocks := c776bounds) (fun c h => Caps73u1.sound c (sub h)) 24 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(307,61)]
def c777tree : CapTree := .leaf
theorem c777 : PaidIndex 24 777 := by
  have sub : c777bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps73u1.bounds)
  exact c777tree.paid (domain := p73.wheel) (blocks := c777bounds) (fun c h => Caps73u1.sound c (sub h)) 24 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(278,56),(297,59)]
def c778tree : CapTree := .leaf
theorem c778 : PaidIndex 24 778 := by
  have sub : c778bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps73u1.bounds)
  exact c778tree.paid (domain := p73.wheel) (blocks := c778bounds) (fun c h => Caps73u1.sound c (sub h)) 24 778 (by decide +kernel)
def c779bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(288,57)]
def c779tree : CapTree := .leaf
theorem c779 : PaidIndex 24 779 := by
  have sub : c779bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps73u1.bounds)
  exact c779tree.paid (domain := p73.wheel) (blocks := c779bounds) (fun c h => Caps73u1.sound c (sub h)) 24 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(279,57)]
def c780tree : CapTree := .leaf
theorem c780 : PaidIndex 24 780 := by
  have sub : c780bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps73u1.bounds)
  exact c780tree.paid (domain := p73.wheel) (blocks := c780bounds) (fun c h => Caps73u1.sound c (sub h)) 24 780 (by decide +kernel)
def c781bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(270,54)]
def c781tree : CapTree := .leaf
theorem c781 : PaidIndex 24 781 := by
  have sub : c781bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps73u1.bounds)
  exact c781tree.paid (domain := p73.wheel) (blocks := c781bounds) (fun c h => Caps73u1.sound c (sub h)) 24 781 (by decide +kernel)
def c782bounds : List (ℕ × ℕ) := [(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(266,53)]
def c782tree : CapTree := .leaf
theorem c782 : PaidIndex 24 782 := by
  have sub : c782bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps73u1.bounds)
  exact c782tree.paid (domain := p73.wheel) (blocks := c782bounds) (fun c h => Caps73u1.sound c (sub h)) 24 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(262,53)]
def c783tree : CapTree := .leaf
theorem c783 : PaidIndex 24 783 := by
  have sub : c783bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps73u1.bounds)
  exact c783tree.paid (domain := p73.wheel) (blocks := c783bounds) (fun c h => Caps73u1.sound c (sub h)) 24 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(253,52)]
def c784tree : CapTree := .leaf
theorem c784 : PaidIndex 24 784 := by
  have sub : c784bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps73u1.bounds)
  exact c784tree.paid (domain := p73.wheel) (blocks := c784bounds) (fun c h => Caps73u1.sound c (sub h)) 24 784 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩,⟨765, c765⟩,⟨766, c766⟩,⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩,⟨779, c779⟩,⟨780, c780⟩,⟨781, c781⟩,⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c785bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50)]
def c785tree : CapTree := .leaf
theorem c785 : PaidIndex 24 785 := by
  have sub : c785bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps73u1.bounds)
  exact c785tree.paid (domain := p73.wheel) (blocks := c785bounds) (fun c h => Caps73u1.sound c (sub h)) 24 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(238,48)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 24 786 := by
  have sub : c786bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps73u1.bounds)
  exact c786tree.paid (domain := p73.wheel) (blocks := c786bounds) (fun c h => Caps73u1.sound c (sub h)) 24 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47)]
def c787tree : CapTree := .leaf
theorem c787 : PaidIndex 24 787 := by
  have sub : c787bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps73u1.bounds)
  exact c787tree.paid (domain := p73.wheel) (blocks := c787bounds) (fun c h => Caps73u1.sound c (sub h)) 24 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(223,47)]
def c788tree : CapTree := .leaf
theorem c788 : PaidIndex 24 788 := by
  have sub : c788bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps73u1.bounds)
  exact c788tree.paid (domain := p73.wheel) (blocks := c788bounds) (fun c h => Caps73u1.sound c (sub h)) 24 788 (by decide +kernel)
def c789bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(216,45)]
def c789tree : CapTree := .leaf
theorem c789 : PaidIndex 24 789 := by
  have sub : c789bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps73u1.bounds)
  exact c789tree.paid (domain := p73.wheel) (blocks := c789bounds) (fun c h => Caps73u1.sound c (sub h)) 24 789 (by decide +kernel)
def c790bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(209,43)]
def c790tree : CapTree := .leaf
theorem c790 : PaidIndex 24 790 := by
  have sub : c790bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps73u1.bounds)
  exact c790tree.paid (domain := p73.wheel) (blocks := c790bounds) (fun c h => Caps73u1.sound c (sub h)) 24 790 (by decide +kernel)
def c791bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(203,43)]
def c791tree : CapTree := .leaf
theorem c791 : PaidIndex 24 791 := by
  have sub : c791bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps73u1.bounds)
  exact c791tree.paid (domain := p73.wheel) (blocks := c791bounds) (fun c h => Caps73u1.sound c (sub h)) 24 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41)]
def c792tree : CapTree := .leaf
theorem c792 : PaidIndex 24 792 := by
  have sub : c792bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps73u1.bounds)
  exact c792tree.paid (domain := p73.wheel) (blocks := c792bounds) (fun c h => Caps73u1.sound c (sub h)) 24 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(190,41)]
def c793tree : CapTree := .leaf
theorem c793 : PaidIndex 24 793 := by
  have sub : c793bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps73u1.bounds)
  exact c793tree.paid (domain := p73.wheel) (blocks := c793bounds) (fun c h => Caps73u1.sound c (sub h)) 24 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(184,39)]
def c794tree : CapTree := .leaf
theorem c794 : PaidIndex 24 794 := by
  have sub : c794bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps73u1.bounds)
  exact c794tree.paid (domain := p73.wheel) (blocks := c794bounds) (fun c h => Caps73u1.sound c (sub h)) 24 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(179,38)]
def c795tree : CapTree := .leaf
theorem c795 : PaidIndex 24 795 := by
  have sub : c795bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps73u1.bounds)
  exact c795tree.paid (domain := p73.wheel) (blocks := c795bounds) (fun c h => Caps73u1.sound c (sub h)) 24 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(173,37)]
def c796tree : CapTree := .leaf
theorem c796 : PaidIndex 24 796 := by
  have sub : c796bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps73u1.bounds)
  exact c796tree.paid (domain := p73.wheel) (blocks := c796bounds) (fun c h => Caps73u1.sound c (sub h)) 24 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36)]
def c797tree : CapTree := .leaf
theorem c797 : PaidIndex 24 797 := by
  have sub : c797bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps73u1.bounds)
  exact c797tree.paid (domain := p73.wheel) (blocks := c797bounds) (fun c h => Caps73u1.sound c (sub h)) 24 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(165,36)]
def c798tree : CapTree := .leaf
theorem c798 : PaidIndex 24 798 := by
  have sub : c798bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps73u1.bounds)
  exact c798tree.paid (domain := p73.wheel) (blocks := c798bounds) (fun c h => Caps73u1.sound c (sub h)) 24 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 24 799 := by
  have sub : c799bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps73u1.bounds)
  exact c799tree.paid (domain := p73.wheel) (blocks := c799bounds) (fun c h => Caps73u1.sound c (sub h)) 24 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(157,34)]
def c800tree : CapTree := .leaf
theorem c800 : PaidIndex 24 800 := by
  have sub : c800bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps73u1.bounds)
  exact c800tree.paid (domain := p73.wheel) (blocks := c800bounds) (fun c h => Caps73u1.sound c (sub h)) 24 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32)]
def c801tree : CapTree := .leaf
theorem c801 : PaidIndex 24 801 := by
  have sub : c801bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps73u1.bounds)
  exact c801tree.paid (domain := p73.wheel) (blocks := c801bounds) (fun c h => Caps73u1.sound c (sub h)) 24 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(147,32)]
def c802tree : CapTree := .leaf
theorem c802 : PaidIndex 24 802 := by
  have sub : c802bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps73u1.bounds)
  exact c802tree.paid (domain := p73.wheel) (blocks := c802bounds) (fun c h => Caps73u1.sound c (sub h)) 24 802 (by decide +kernel)
def c803bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(143,31)]
def c803tree : CapTree := .leaf
theorem c803 : PaidIndex 24 803 := by
  have sub : c803bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps73u1.bounds)
  exact c803tree.paid (domain := p73.wheel) (blocks := c803bounds) (fun c h => Caps73u1.sound c (sub h)) 24 803 (by decide +kernel)
def c804bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(138,30)]
def c804tree : CapTree := .leaf
theorem c804 : PaidIndex 24 804 := by
  have sub : c804bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c804bounds.Sublist Caps73u1.bounds)
  exact c804tree.paid (domain := p73.wheel) (blocks := c804bounds) (fun c h => Caps73u1.sound c (sub h)) 24 804 (by decide +kernel)
def c805bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(130,28),(134,29)]
def c805tree : CapTree := .leaf
theorem c805 : PaidIndex 24 805 := by
  have sub : c805bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c805bounds.Sublist Caps73u1.bounds)
  exact c805tree.paid (domain := p73.wheel) (blocks := c805bounds) (fun c h => Caps73u1.sound c (sub h)) 24 805 (by decide +kernel)
def c806bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28)]
def c806tree : CapTree := .leaf
theorem c806 : PaidIndex 24 806 := by
  have sub : c806bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c806bounds.Sublist Caps73u1.bounds)
  exact c806tree.paid (domain := p73.wheel) (blocks := c806bounds) (fun c h => Caps73u1.sound c (sub h)) 24 806 (by decide +kernel)
def c807bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(126,27)]
def c807tree : CapTree := .leaf
theorem c807 : PaidIndex 24 807 := by
  have sub : c807bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c807bounds.Sublist Caps73u1.bounds)
  exact c807tree.paid (domain := p73.wheel) (blocks := c807bounds) (fun c h => Caps73u1.sound c (sub h)) 24 807 (by decide +kernel)
def c808bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(122,27)]
def c808tree : CapTree := .leaf
theorem c808 : PaidIndex 24 808 := by
  have sub : c808bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c808bounds.Sublist Caps73u1.bounds)
  exact c808tree.paid (domain := p73.wheel) (blocks := c808bounds) (fun c h => Caps73u1.sound c (sub h)) 24 808 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩,⟨789, c789⟩,⟨790, c790⟩,⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩,⟨803, c803⟩,⟨804, c804⟩,⟨805, c805⟩,⟨806, c806⟩,⟨807, c807⟩,⟨808, c808⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part07
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow24Part08
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c809bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(118,26)]
def c809tree : CapTree := .leaf
theorem c809 : PaidIndex 24 809 := by
  have sub : c809bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c809bounds.Sublist Caps73u1.bounds)
  exact c809tree.paid (domain := p73.wheel) (blocks := c809bounds) (fun c h => Caps73u1.sound c (sub h)) 24 809 (by decide +kernel)
def c810bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(114,25)]
def c810tree : CapTree := .leaf
theorem c810 : PaidIndex 24 810 := by
  have sub : c810bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c810bounds.Sublist Caps73u1.bounds)
  exact c810tree.paid (domain := p73.wheel) (blocks := c810bounds) (fun c h => Caps73u1.sound c (sub h)) 24 810 (by decide +kernel)
def c811bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(111,25)]
def c811tree : CapTree := .leaf
theorem c811 : PaidIndex 24 811 := by
  have sub : c811bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c811bounds.Sublist Caps73u1.bounds)
  exact c811tree.paid (domain := p73.wheel) (blocks := c811bounds) (fun c h => Caps73u1.sound c (sub h)) 24 811 (by decide +kernel)
def c894bounds : List (ℕ × ℕ) := [(9,4),(10,4)]
def c894tree : CapTree := (.slab (.slab (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf)))) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.slab (.slab .leaf .leaf) .leaf))
theorem c894 : PaidIndex 24 894 := by
  have sub : c894bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c894bounds.Sublist Caps73u1.bounds)
  exact c894tree.paid (domain := p73.wheel) (blocks := c894bounds) (fun c h => Caps73u1.sound c (sub h)) 24 894 (by decide +kernel)
def c895bounds : List (ℕ × ℕ) := [(9,4),(10,4)]
def c895tree : CapTree := (.slab (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf))) (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf)))
theorem c895 : PaidIndex 24 895 := by
  have sub : c895bounds ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : c895bounds.Sublist Caps73u1.bounds)
  exact c895tree.paid (domain := p73.wheel) (blocks := c895bounds) (fun c h => Caps73u1.sound c (sub h)) 24 895 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 24 j } := [⟨809, c809⟩,⟨810, c810⟩,⟨811, c811⟩,⟨894, c894⟩,⟨895, c895⟩]
def batch : PaidBatch 24 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 5 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow24Part08
