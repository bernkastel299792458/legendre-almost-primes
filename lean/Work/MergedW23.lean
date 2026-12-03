import Caps67u1
import Caps67u4
import LegendreP2.Proofs.H25.Registry
import WheelRow23Part00
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part01
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c623bounds : List (ℕ × ℕ) := [(10756,1634),(11068,1678),(11416,1727),(11772,1781),(12240,1837),(12748,1910),(13324,1988),(13948,2073),(13980,2079),(14088,2096),(14236,2114),(14536,2158),(14860,2203),(15216,2251),(15632,2306),(16092,2369),(16616,2439),(17232,2518),(17912,2612),(18416,2675)]
def c623tree : CapTree := (.slab .leaf .leaf)
theorem c623 : PaidIndex 23 623 := by
  have sub : c623bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c623bounds.Sublist Caps67u4.bounds)
  exact c623tree.paid (domain := p67.wheel) (blocks := c623bounds) (fun c h => Caps67u4.sound c (sub h)) 23 623 (by decide +kernel)
def c624bounds : List (ℕ × ℕ) := [(10440,1589),(10724,1630),(11052,1674),(11400,1725),(11764,1779),(12228,1836),(12744,1909),(13324,1988),(13500,2014),(13684,2038),(13740,2047),(14016,2084),(14324,2125),(14644,2172),(14992,2221),(15396,2273),(15844,2335),(16356,2403),(16912,2480),(17576,2565),(17868,2607)]
def c624tree : CapTree := (.slab .leaf .leaf)
theorem c624 : PaidIndex 23 624 := by
  have sub : c624bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c624bounds.Sublist Caps67u4.bounds)
  exact c624tree.paid (domain := p67.wheel) (blocks := c624bounds) (fun c h => Caps67u4.sound c (sub h)) 23 624 (by decide +kernel)
def c625bounds : List (ℕ × ℕ) := [(10112,1547),(10380,1581),(10692,1623),(11040,1672),(11416,1727),(11820,1784),(12304,1849),(12852,1924),(13112,1960),(13288,1982),(13344,1991),(13604,2027),(13896,2067),(14220,2111),(14552,2161),(14916,2211),(15332,2266),(15796,2329),(16328,2400),(16920,2481),(17336,2535)]
def c625tree : CapTree := (.slab .leaf .leaf)
theorem c625 : PaidIndex 23 625 := by
  have sub : c625bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c625bounds.Sublist Caps67u4.bounds)
  exact c625tree.paid (domain := p67.wheel) (blocks := c625bounds) (fun c h => Caps67u4.sound c (sub h)) 23 625 (by decide +kernel)
def c626bounds : List (ℕ × ℕ) := [(9880,1508),(10132,1549),(10440,1589),(10772,1637),(11132,1689),(11556,1746),(12052,1812),(12604,1890),(12740,1907),(12904,1930),(12960,1941),(13192,1974),(13480,2010),(13788,2053),(14124,2100),(14488,2152),(14884,2207),(15336,2267),(15848,2336),(16440,2414),(16820,2465)]
def c626tree : CapTree := (.slab .leaf .leaf)
theorem c626 : PaidIndex 23 626 := by
  have sub : c626bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c626bounds.Sublist Caps67u4.bounds)
  exact c626tree.paid (domain := p67.wheel) (blocks := c626bounds) (fun c h => Caps67u4.sound c (sub h)) 23 626 (by decide +kernel)
def c627bounds : List (ℕ × ℕ) := [(9560,1467),(9808,1500),(10068,1539),(10376,1580),(10716,1627),(11088,1682),(11508,1740),(12000,1806),(12348,1855),(12528,1883),(12748,1910),(12992,1944),(13248,1981),(13552,2020),(13892,2066),(14260,2118),(14672,2174),(15096,2237),(15592,2302),(16172,2377),(16320,2399)]
def c627tree : CapTree := (.slab .leaf .leaf)
theorem c627 : PaidIndex 23 627 := by
  have sub : c627bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c627bounds.Sublist Caps67u4.bounds)
  exact c627tree.paid (domain := p67.wheel) (blocks := c627bounds) (fun c h => Caps67u4.sound c (sub h)) 23 627 (by decide +kernel)
def c628bounds : List (ℕ × ℕ) := [(9288,1430),(9528,1463),(9812,1501),(10108,1546),(10456,1592),(10840,1647),(11268,1708),(11740,1775),(12020,1808),(12168,1828),(12256,1840),(12492,1876),(12760,1912),(13064,1953),(13380,1998),(13744,2048),(14168,2103),(14596,2168),(15064,2234),(15632,2306),(15836,2334)]
def c628tree : CapTree := (.slab .leaf .leaf)
theorem c628 : PaidIndex 23 628 := by
  have sub : c628bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c628bounds.Sublist Caps67u4.bounds)
  exact c628tree.paid (domain := p67.wheel) (blocks := c628bounds) (fun c h => Caps67u4.sound c (sub h)) 23 628 (by decide +kernel)
def c629bounds : List (ℕ × ℕ) := [(9000,1392),(9216,1419),(9452,1453),(9744,1490),(10056,1536),(10424,1586),(10828,1644),(11268,1708),(11632,1758),(11760,1777),(11792,1782),(11816,1784),(12000,1806),(12252,1839),(12500,1877),(12780,1915),(13092,1958),(13440,2005),(13836,2059),(14300,2120),(14784,2190),(15328,2265),(15364,2271)]
def c629tree : CapTree := (.slab .leaf .leaf)
theorem c629 : PaidIndex 23 629 := by
  have sub : c629bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c629bounds.Sublist Caps67u4.bounds)
  exact c629tree.paid (domain := p67.wheel) (blocks := c629bounds) (fun c h => Caps67u4.sound c (sub h)) 23 629 (by decide +kernel)
def c630bounds : List (ℕ × ℕ) := [(8820,1360),(9060,1397),(9328,1436),(9664,1479),(10012,1532),(10428,1587),(10888,1653),(11340,1716),(11412,1726),(11472,1737),(11556,1746),(11768,1780),(12052,1812),(12348,1855),(12684,1902),(13064,1953),(13488,2012),(13968,2077),(14484,2151),(14908,2210)]
def c630tree : CapTree := (.slab .leaf .leaf)
theorem c630 : PaidIndex 23 630 := by
  have sub : c630bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c630bounds.Sublist Caps67u4.bounds)
  exact c630tree.paid (domain := p67.wheel) (blocks := c630bounds) (fun c h => Caps67u4.sound c (sub h)) 23 630 (by decide +kernel)
def c631bounds : List (ℕ × ℕ) := [(8536,1322),(8760,1353),(8984,1389),(9256,1425),(9568,1468),(9944,1517),(10360,1577),(10824,1643),(10980,1666),(11136,1690),(11140,1692),(11328,1715),(11552,1745),(11768,1780),(12056,1813),(12356,1857),(12684,1902),(13072,1954),(13500,2014),(13988,2080),(14464,2148)]
def c631tree : CapTree := (.slab .leaf .leaf)
theorem c631 : PaidIndex 23 631 := by
  have sub : c631bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c631bounds.Sublist Caps67u4.bounds)
  exact c631tree.paid (domain := p67.wheel) (blocks := c631bounds) (fun c h => Caps67u4.sound c (sub h)) 23 631 (by decide +kernel)
def c632bounds : List (ℕ × ℕ) := [(8300,1289),(8528,1320),(8792,1356),(9060,1397),(9364,1441),(9736,1489),(10120,1548),(10588,1609),(10692,1623),(10820,1642),(10884,1652),(11084,1681),(11300,1712),(11556,1746),(11820,1784),(12124,1826),(12480,1873),(12888,1928),(13344,1991),(13860,2061),(14032,2088)]
def c632tree : CapTree := (.slab .leaf .leaf)
theorem c632 : PaidIndex 23 632 := by
  have sub : c632bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c632bounds.Sublist Caps67u4.bounds)
  exact c632tree.paid (domain := p67.wheel) (blocks := c632bounds) (fun c h => Caps67u4.sound c (sub h)) 23 632 (by decide +kernel)
def c633bounds : List (ℕ × ℕ) := [(8072,1256),(8272,1287),(8512,1318),(8796,1357),(9084,1402),(9420,1448),(9816,1502),(10272,1565),(10372,1579),(10508,1598),(10576,1606),(10776,1638),(11000,1669),(11240,1703),(11508,1740),(11792,1782),(12124,1826),(12500,1877),(12944,1936),(13424,2004),(13616,2029)]
def c633tree : CapTree := (.slab .leaf .leaf)
theorem c633 : PaidIndex 23 633 := by
  have sub : c633bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c633bounds.Sublist Caps67u4.bounds)
  exact c633tree.paid (domain := p67.wheel) (blocks := c633bounds) (fun c h => Caps67u4.sound c (sub h)) 23 633 (by decide +kernel)
def c634bounds : List (ℕ × ℕ) := [(7844,1222),(8040,1251),(8248,1283),(8496,1316),(8792,1356),(9088,1403),(9432,1450),(9848,1505),(10052,1535),(10204,1558),(10216,1558),(10408,1583),(10624,1613),(10840,1647),(11076,1680),(11344,1717),(11632,1758),(11976,1803),(12348,1855),(12772,1914),(13208,1977)]
def c634tree : CapTree := (.slab .leaf .leaf)
theorem c634 : PaidIndex 23 634 := by
  have sub : c634bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c634bounds.Sublist Caps67u4.bounds)
  exact c634tree.paid (domain := p67.wheel) (blocks := c634bounds) (fun c h => Caps67u4.sound c (sub h)) 23 634 (by decide +kernel)
def c635bounds : List (ℕ × ℕ) := [(7636,1192),(7856,1223),(8076,1257),(8328,1293),(8628,1334),(8952,1382),(9320,1434),(9756,1492),(9780,1496),(9908,1514),(9960,1521),(10132,1549),(10356,1576),(10612,1611),(10860,1651),(11136,1690),(11440,1732),(11768,1780),(12196,1831),(12660,1897),(12816,1919)]
def c635tree : CapTree := (.slab .leaf .leaf)
theorem c635 : PaidIndex 23 635 := by
  have sub : c635bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c635bounds.Sublist Caps67u4.bounds)
  exact c635tree.paid (domain := p67.wheel) (blocks := c635bounds) (fun c h => Caps67u4.sound c (sub h)) 23 635 (by decide +kernel)
def c636bounds : List (ℕ × ℕ) := [(7360,1159),(7532,1180),(7728,1207),(7960,1239),(8204,1276),(8492,1315),(8820,1360),(9160,1413),(9464,1455),(9568,1468),(9608,1474),(9620,1475),(9780,1496),(9964,1523),(10152,1551),(10380,1581),(10644,1616),(10912,1658),(11204,1699),(11552,1745),(11940,1799),(12368,1860),(12436,1867)]
def c636tree : CapTree := (.slab .leaf .leaf)
theorem c636 : PaidIndex 23 636 := by
  have sub : c636bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c636bounds.Sublist Caps67u4.bounds)
  exact c636tree.paid (domain := p67.wheel) (blocks := c636bounds) (fun c h => Caps67u4.sound c (sub h)) 23 636 (by decide +kernel)
def c637bounds : List (ℕ × ℕ) := [(7264,1143),(7412,1164),(7608,1188),(7836,1220),(8072,1256),(8332,1294),(8656,1336),(8980,1388),(9308,1433),(9344,1440),(9432,1450),(9580,1469),(9756,1492),(9952,1519),(10144,1550),(10376,1580),(10644,1616),(10912,1658),(11204,1699),(11552,1745),(11940,1799),(12064,1814)]
def c637tree : CapTree := (.slab .leaf .leaf)
theorem c637 : PaidIndex 23 637 := by
  have sub : c637bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c637bounds.Sublist Caps67u4.bounds)
  exact c637tree.paid (domain := p67.wheel) (blocks := c637bounds) (fun c h => Caps67u4.sound c (sub h)) 23 637 (by decide +kernel)
def c638bounds : List (ℕ × ℕ) := [(7180,1130),(7336,1155),(7532,1180),(7776,1211),(8040,1251),(8328,1293),(8672,1339),(9032,1395),(9204,1417),(9208,1418),(9336,1438),(9504,1459),(9708,1485),(9944,1517),(10176,1554),(10444,1590),(10740,1632),(11068,1678),(11424,1728),(11820,1784),(11884,1790)]
def c638tree : CapTree := (.slab .leaf .leaf)
theorem c638 : PaidIndex 23 638 := by
  have sub : c638bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c638bounds.Sublist Caps67u4.bounds)
  exact c638tree.paid (domain := p67.wheel) (blocks := c638bounds) (fun c h => Caps67u4.sound c (sub h)) 23 638 (by decide +kernel)
def c639bounds : List (ℕ × ℕ) := [(6988,1102),(7152,1127),(7324,1153),(7572,1181),(7840,1221),(8120,1264),(8448,1309),(8824,1362),(8944,1380),(9072,1400),(9076,1401),(9240,1421),(9412,1447),(9608,1474),(9848,1505),(10092,1543),(10380,1581),(10712,1626),(11068,1678),(11456,1734),(11708,1768)]
def c639tree : CapTree := (.slab .leaf .leaf)
theorem c639 : PaidIndex 23 639 := by
  have sub : c639bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c639bounds.Sublist Caps67u4.bounds)
  exact c639tree.paid (domain := p67.wheel) (blocks := c639bounds) (fun c h => Caps67u4.sound c (sub h)) 23 639 (by decide +kernel)
def c640bounds : List (ℕ × ℕ) := [(6792,1073),(6972,1098),(7152,1127),(7340,1156),(7600,1186),(7888,1228),(8196,1275),(8560,1325),(8700,1343),(8808,1360),(8852,1366),(8988,1390),(9144,1411),(9328,1436),(9532,1464),(9784,1497),(10056,1536),(10372,1579),(10716,1627),(11088,1682),(11356,1718)]
def c640tree : CapTree := (.slab .leaf .leaf)
theorem c640 : PaidIndex 23 640 := by
  have sub : c640bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c640bounds.Sublist Caps67u4.bounds)
  exact c640tree.paid (domain := p67.wheel) (blocks := c640bounds) (fun c h => Caps67u4.sound c (sub h)) 23 640 (by decide +kernel)
def c641bounds : List (ℕ × ℕ) := [(6580,1043),(6736,1063),(6904,1089),(7084,1116),(7268,1145),(7504,1175),(7780,1213),(8076,1257),(8404,1304),(8408,1305),(8520,1319),(8556,1325),(8668,1338),(8820,1360),(8964,1384),(9124,1407),(9300,1432),(9508,1460),(9756,1492),(10012,1532),(10328,1572),(10680,1621),(11020,1671)]
def c641tree : CapTree := (.slab .leaf .leaf)
theorem c641 : PaidIndex 23 641 := by
  have sub : c641bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c641bounds.Sublist Caps67u4.bounds)
  exact c641tree.paid (domain := p67.wheel) (blocks := c641bounds) (fun c h => Caps67u4.sound c (sub h)) 23 641 (by decide +kernel)
def c642bounds : List (ℕ × ℕ) := [(6416,1017),(6568,1041),(6744,1065),(6936,1093),(7144,1125),(7360,1159),(7652,1194),(7972,1241),(8176,1271),(8300,1289),(8308,1291),(8444,1308),(8616,1331),(8800,1358),(8976,1387),(9168,1415),(9404,1445),(9692,1482),(9984,1528),(10348,1574),(10692,1623)]
def c642tree : CapTree := (.slab .leaf .leaf)
theorem c642 : PaidIndex 23 642 := by
  have sub : c642bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c642bounds.Sublist Caps67u4.bounds)
  exact c642tree.paid (domain := p67.wheel) (blocks := c642bounds) (fun c h => Caps67u4.sound c (sub h)) 23 642 (by decide +kernel)
def c643bounds : List (ℕ × ℕ) := [(6220,989),(6368,1010),(6540,1034),(6724,1061),(6916,1091),(7124,1123),(7340,1156),(7628,1191),(7940,1235),(7956,1238),(8040,1251),(8068,1256),(8144,1268),(8256,1284),(8400,1302),(8560,1325),(8744,1350),(8932,1379),(9132,1409),(9352,1440),(9632,1475),(9952,1519),(10304,1569),(10372,1579)]
def c643tree : CapTree := (.slab .leaf .leaf)
theorem c643 : PaidIndex 23 643 := by
  have sub : c643bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c643bounds.Sublist Caps67u4.bounds)
  exact c643tree.paid (domain := p67.wheel) (blocks := c643bounds) (fun c h => Caps67u4.sound c (sub h)) 23 643 (by decide +kernel)
def c644bounds : List (ℕ × ℕ) := [(6060,967),(6220,989),(6408,1015),(6604,1046),(6832,1078),(7080,1115),(7340,1156),(7672,1198),(7720,1206),(7836,1220),(7860,1224),(8020,1247),(8184,1272),(8372,1298),(8600,1328),(8832,1364),(9076,1401),(9352,1440),(9700,1483),(10064,1538)]
def c644tree : CapTree := (.slab .leaf .leaf)
theorem c644 : PaidIndex 23 644 := by
  have sub : c644bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c644bounds.Sublist Caps67u4.bounds)
  exact c644tree.paid (domain := p67.wheel) (blocks := c644bounds) (fun c h => Caps67u4.sound c (sub h)) 23 644 (by decide +kernel)
def c645bounds : List (ℕ × ℕ) := [(5896,941),(6044,964),(6216,988),(6412,1016),(6624,1048),(6872,1083),(7124,1123),(7412,1164),(7500,1173),(7608,1188),(7628,1191),(7776,1211),(7940,1235),(8100,1261),(8268,1286),(8480,1313),(8724,1347),(8964,1384),(9244,1423),(9568,1468),(9764,1494)]
def c645tree : CapTree := (.slab .leaf .leaf)
theorem c645 : PaidIndex 23 645 := by
  have sub : c645bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c645bounds.Sublist Caps67u4.bounds)
  exact c645tree.paid (domain := p67.wheel) (blocks := c645bounds) (fun c h => Caps67u4.sound c (sub h)) 23 645 (by decide +kernel)
def c646bounds : List (ℕ × ℕ) := [(5732,915),(5868,937),(6020,959),(6180,983),(6368,1010),(6568,1041),(6796,1074),(7056,1111),(7236,1139),(7308,1149),(7332,1154),(7388,1161),(7392,1161),(7500,1173),(7628,1191),(7776,1211),(7940,1235),(8100,1261),(8272,1287),(8488,1314),(8724,1347),(8964,1384),(9248,1424),(9476,1456)]
def c646tree : CapTree := (.slab .leaf .leaf)
theorem c646 : PaidIndex 23 646 := by
  have sub : c646bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c646bounds.Sublist Caps67u4.bounds)
  exact c646tree.paid (domain := p67.wheel) (blocks := c646bounds) (fun c h => Caps67u4.sound c (sub h)) 23 646 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨623, c623⟩,⟨624, c624⟩,⟨625, c625⟩,⟨626, c626⟩,⟨627, c627⟩,⟨628, c628⟩,⟨629, c629⟩,⟨630, c630⟩,⟨631, c631⟩,⟨632, c632⟩,⟨633, c633⟩,⟨634, c634⟩,⟨635, c635⟩,⟨636, c636⟩,⟨637, c637⟩,⟨638, c638⟩,⟨639, c639⟩,⟨640, c640⟩,⟨641, c641⟩,⟨642, c642⟩,⟨643, c643⟩,⟨644, c644⟩,⟨645, c645⟩,⟨646, c646⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part01
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part02
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c647bounds : List (ℕ × ℕ) := [(5548,892),(5688,910),(5836,933),(6008,957),(6204,986),(6420,1018),(6648,1053),(6916,1091),(7044,1110),(7124,1123),(7172,1130),(7204,1135),(7300,1148),(7404,1163),(7532,1180),(7692,1200),(7872,1226),(8064,1255),(8260,1285),(8500,1317),(8764,1355),(9060,1397),(9192,1416)]
def c647tree : CapTree := (.slab .leaf .leaf)
theorem c647 : PaidIndex 23 647 := by
  have sub : c647bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c647bounds.Sublist Caps67u4.bounds)
  exact c647tree.paid (domain := p67.wheel) (blocks := c647bounds) (fun c h => Caps67u4.sound c (sub h)) 23 647 (by decide +kernel)
def c648bounds : List (ℕ × ℕ) := [(5388,871),(5500,887),(5656,906),(5828,932),(6024,960),(6248,992),(6500,1029),(6780,1070),(6864,1082),(6968,1098),(6972,1098),(7084,1116),(7200,1133),(7320,1151),(7488,1171),(7672,1198),(7888,1228),(8104,1262),(8344,1297),(8640,1335),(8920,1379)]
def c648tree : CapTree := (.slab .leaf .leaf)
theorem c648 : PaidIndex 23 648 := by
  have sub : c648bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c648bounds.Sublist Caps67u4.bounds)
  exact c648tree.paid (domain := p67.wheel) (blocks := c648bounds) (fun c h => Caps67u4.sound c (sub h)) 23 648 (by decide +kernel)
def c649bounds : List (ℕ × ℕ) := [(5260,850),(5380,870),(5532,889),(5732,915),(5956,948),(6192,985),(6468,1024),(6668,1055),(6764,1069),(6788,1072),(6916,1091),(7056,1111),(7200,1133),(7348,1157),(7572,1181),(7804,1217),(8052,1254),(8332,1294),(8652,1336)]
def c649tree : CapTree := (.slab .leaf .leaf)
theorem c649 : PaidIndex 23 649 := by
  have sub : c649bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c649bounds.Sublist Caps67u4.bounds)
  exact c649tree.paid (domain := p67.wheel) (blocks := c649bounds) (fun c h => Caps67u4.sound c (sub h)) 23 649 (by decide +kernel)
def c650bounds : List (ℕ × ℕ) := [(5124,828),(5260,850),(5392,872),(5556,893),(5760,921),(6000,955),(6268,995),(6480,1026),(6564,1040),(6568,1041),(6584,1044),(6724,1061),(6872,1083),(7024,1107),(7192,1132),(7360,1159),(7600,1186),(7864,1225),(8140,1267),(8396,1302)]
def c650tree : CapTree := (.slab .leaf .leaf)
theorem c650 : PaidIndex 23 650 := by
  have sub : c650bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c650bounds.Sublist Caps67u4.bounds)
  exact c650tree.paid (domain := p67.wheel) (blocks := c650bounds) (fun c h => Caps67u4.sound c (sub h)) 23 650 (by decide +kernel)
def c651bounds : List (ℕ × ℕ) := [(4968,806),(5108,825),(5256,848),(5392,872),(5588,895),(5808,927),(6044,964),(6284,999),(6312,1003),(6380,1011),(6396,1013),(6516,1031),(6640,1051),(6780,1070),(6936,1093),(7096,1118),(7264,1143),(7488,1171),(7728,1207),(8012,1246),(8148,1269)]
def c651tree : CapTree := (.slab .leaf .leaf)
theorem c651 : PaidIndex 23 651 := by
  have sub : c651bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c651bounds.Sublist Caps67u4.bounds)
  exact c651tree.paid (domain := p67.wheel) (blocks := c651bounds) (fun c h => Caps67u4.sound c (sub h)) 23 651 (by decide +kernel)
def c652bounds : List (ℕ × ℕ) := [(4816,783),(4924,799),(5024,817),(5160,834),(5296,857),(5444,879),(5644,904),(5868,937),(6096,970),(6112,974),(6180,983),(6196,986),(6276,997),(6384,1012),(6512,1030),(6636,1050),(6780,1070),(6936,1093),(7104,1119),(7284,1146),(7504,1175),(7772,1210),(7904,1231)]
def c652tree : CapTree := (.slab .leaf .leaf)
theorem c652 : PaidIndex 23 652 := by
  have sub : c652bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c652bounds.Sublist Caps67u4.bounds)
  exact c652tree.paid (domain := p67.wheel) (blocks := c652bounds) (fun c h => Caps67u4.sound c (sub h)) 23 652 (by decide +kernel)
def c653bounds : List (ℕ × ℕ) := [(4772,775),(4904,795),(5024,817),(5176,837),(5344,862),(5532,889),(5764,922),(6016,959),(6020,959),(6112,974),(6220,989),(6348,1007),(6484,1028),(6636,1050),(6796,1074),(6980,1100),(7180,1130),(7392,1161),(7668,1197)]
def c653tree : CapTree := (.slab .leaf .leaf)
theorem c653 : PaidIndex 23 653 := by
  have sub : c653bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c653bounds.Sublist Caps67u4.bounds)
  exact c653tree.paid (domain := p67.wheel) (blocks := c653bounds) (fun c h => Caps67u4.sound c (sub h)) 23 653 (by decide +kernel)
def c654bounds : List (ℕ × ℕ) := [(4680,764),(4800,779),(4928,800),(5060,821),(5200,843),(5364,865),(5556,893),(5804,926),(5928,945),(5940,945),(6024,960),(6120,975),(6232,991),(6360,1009),(6500,1029),(6644,1052),(6808,1075),(6988,1102),(7188,1131),(7412,1164),(7552,1181)]
def c654tree : CapTree := (.slab .leaf .leaf)
theorem c654 : PaidIndex 23 654 := by
  have sub : c654bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c654bounds.Sublist Caps67u4.bounds)
  exact c654tree.paid (domain := p67.wheel) (blocks := c654bounds) (fun c h => Caps67u4.sound c (sub h)) 23 654 (by decide +kernel)
def c655bounds : List (ℕ × ℕ) := [(4540,742),(4640,755),(4748,773),(4864,791),(4996,810),(5136,831),(5292,856),(5480,882),(5724,913),(5748,918),(5824,930),(5840,934),(5916,943),(6012,958),(6104,973),(6216,988),(6336,1006),(6480,1026),(6628,1049),(6792,1073),(6976,1099),(7168,1129),(7364,1160),(7440,1167)]
def c655tree : CapTree := (.slab .leaf .leaf)
theorem c655 : PaidIndex 23 655 := by
  have sub : c655bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c655bounds.Sublist Caps67u4.bounds)
  exact c655tree.paid (domain := p67.wheel) (blocks := c655bounds) (fun c h => Caps67u4.sound c (sub h)) 23 655 (by decide +kernel)
def c656bounds : List (ℕ × ℕ) := [(4424,721),(4528,740),(4644,757),(4788,777),(4932,801),(5108,825),(5280,853),(5484,883),(5588,895),(5672,908),(5676,908),(5764,922),(5860,936),(5988,952),(6104,973),(6248,992),(6408,1015),(6568,1041),(6752,1067),(6960,1097),(7188,1131),(7220,1137)]
def c656tree : CapTree := (.slab .leaf .leaf)
theorem c656 : PaidIndex 23 656 := by
  have sub : c656bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c656bounds.Sublist Caps67u4.bounds)
  exact c656tree.paid (domain := p67.wheel) (blocks := c656bounds) (fun c h => Caps67u4.sound c (sub h)) 23 656 (by decide +kernel)
def c657bounds : List (ℕ × ℕ) := [(4328,706),(4436,726),(4564,744),(4684,765),(4836,786),(5000,811),(5184,839),(5380,870),(5388,871),(5436,878),(5496,886),(5508,888),(5592,896),(5708,911),(5824,930),(5964,949),(6100,972),(6264,994),(6440,1021),(6628,1049),(6852,1080),(7004,1104)]
def c657tree : CapTree := (.slab .leaf .leaf)
theorem c657 : PaidIndex 23 657 := by
  have sub : c657bounds ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : c657bounds.Sublist Caps67u4.bounds)
  exact c657tree.paid (domain := p67.wheel) (blocks := c657bounds) (fun c h => Caps67u4.sound c (sub h)) 23 657 (by decide +kernel)
def c658bounds : List (ℕ × ℕ) := [(4230,687),(4380,710),(4542,735),(4720,763),(4928,793),(5176,828),(5292,847),(5348,855),(5402,863),(5556,881),(5726,906),(5910,934),(6114,964),(6354,997),(6620,1037),(6795,1064)]
def c658tree : CapTree := (.slab .leaf .leaf)
theorem c658 : PaidIndex 23 658 := by
  have sub : c658bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c658bounds.Sublist Caps67u1.bounds)
  exact c658tree.paid (domain := p67.wheel) (blocks := c658bounds) (fun c h => Caps67u1.sound c (sub h)) 23 658 (by decide +kernel)
def c659bounds : List (ℕ × ℕ) := [(3995,652),(4010,655),(4020,657),(4032,659),(4040,661),(4044,662),(4052,663),(4060,664),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4116,673),(4142,675),(4170,679),(4206,684),(4246,690),(4302,696),(4346,705),(4386,712),(4430,719),(4470,726),(4512,733),(4580,740),(4643,750),(4714,760),(4790,773),(4878,785),(4970,800),(5072,815),(5190,832),(5312,851),(5466,871),(5664,896),(5880,929),(6114,964),(6402,1003),(6592,1035)]
def c659tree : CapTree := .leaf
theorem c659 : PaidIndex 23 659 := by
  have sub : c659bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c659bounds.Sublist Caps67u1.bounds)
  exact c659tree.paid (domain := p67.wheel) (blocks := c659bounds) (fun c h => Caps67u1.sound c (sub h)) 23 659 (by decide +kernel)
def c660bounds : List (ℕ × ℕ) := [(3894,635),(3920,640),(3960,645),(3976,651),(3998,654),(4026,658),(4044,662),(4066,665),(4086,669),(4112,672),(4156,676),(4206,684),(4254,692),(4326,700),(4382,711),(4436,720),(4500,730),(4580,740),(4652,753),(4734,765),(4822,779),(4928,793),(5042,811),(5180,829),(5324,852),(5502,876),(5720,905),(5964,941),(6256,981),(6396,1003)]
def c660tree : CapTree := .leaf
theorem c660 : PaidIndex 23 660 := by
  have sub : c660bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c660bounds.Sublist Caps67u1.bounds)
  exact c660tree.paid (domain := p67.wheel) (blocks := c660bounds) (fun c h => Caps67u1.sound c (sub h)) 23 660 (by decide +kernel)
def c661bounds : List (ℕ × ℕ) := [(3780,618),(3792,622),(3804,624),(3820,626),(3842,629),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5640,893),(5880,929),(6152,968),(6206,976)]
def c661tree : CapTree := .leaf
theorem c661 : PaidIndex 23 661 := by
  have sub : c661bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c661bounds.Sublist Caps67u1.bounds)
  exact c661tree.paid (domain := p67.wheel) (blocks := c661bounds) (fun c h => Caps67u1.sound c (sub h)) 23 661 (by decide +kernel)
def c662bounds : List (ℕ × ℕ) := [(3782,619),(3924,641),(4066,665),(4242,689),(4430,719),(4643,750),(4714,760),(4756,770),(4806,777),(4924,792),(5042,811),(5186,831),(5344,854),(5546,880),(5762,913),(6010,949),(6021,951)]
def c662tree : CapTree := (.slab .leaf .leaf)
theorem c662 : PaidIndex 23 662 := by
  have sub : c662bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c662bounds.Sublist Caps67u1.bounds)
  exact c662tree.paid (domain := p67.wheel) (blocks := c662bounds) (fun c h => Caps67u1.sound c (sub h)) 23 662 (by decide +kernel)
def c663bounds : List (ℕ × ℕ) := [(3666,603),(3796,623),(3960,645),(4116,673),(4326,700),(4542,735),(4584,741),(4618,743),(4690,757),(4800,775),(4928,793),(5068,814),(5234,837),(5420,864),(5652,895),(5842,925)]
def c663tree : CapTree := (.slab .leaf .leaf)
theorem c663 : PaidIndex 23 663 := by
  have sub : c663bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c663bounds.Sublist Caps67u1.bounds)
  exact c663tree.paid (domain := p67.wheel) (blocks := c663bounds) (fun c h => Caps67u1.sound c (sub h)) 23 663 (by decide +kernel)
def c664bounds : List (ℕ × ℕ) := [(3552,587),(3674,605),(3820,626),(3976,651),(4160,677),(4374,709),(4436,720),(4485,728),(4536,734),(4643,750),(4746,768),(4878,785),(5012,807),(5184,830),(5364,857),(5612,888),(5668,897)]
def c664tree : CapTree := (.slab .leaf .leaf)
theorem c664 : PaidIndex 23 664 := by
  have sub : c664bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c664bounds.Sublist Caps67u1.bounds)
  exact c664tree.paid (domain := p67.wheel) (blocks := c664bounds) (fun c h => Caps67u1.sound c (sub h)) 23 664 (by decide +kernel)
def c665bounds : List (ℕ × ℕ) := [(3456,573),(3576,591),(3714,611),(3894,635),(4070,666),(4302,696),(4334,702),(4355,706),(4436,720),(4552,737),(4686,756),(4806,777),(4958,798),(5130,823),(5324,852),(5499,876)]
def c665tree : CapTree := (.slab .leaf .leaf)
theorem c665 : PaidIndex 23 665 := by
  have sub : c665bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c665bounds.Sublist Caps67u1.bounds)
  exact c665tree.paid (domain := p67.wheel) (blocks := c665bounds) (fun c h => Caps67u1.sound c (sub h)) 23 665 (by decide +kernel)
def c666bounds : List (ℕ × ℕ) := [(3347,556),(3456,573),(3576,591),(3716,612),(3894,635),(4070,666),(4202,683),(4229,687),(4314,699),(4427,717),(4548,736),(4686,756),(4822,779),(4980,802),(5176,828),(5336,854)]
def c666tree : CapTree := (.slab .leaf .leaf)
theorem c666 : PaidIndex 23 666 := by
  have sub : c666bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c666bounds.Sublist Caps67u1.bounds)
  exact c666tree.paid (domain := p67.wheel) (blocks := c666bounds) (fun c h => Caps67u1.sound c (sub h)) 23 666 (by decide +kernel)
def c667bounds : List (ℕ × ℕ) := [(3276,544),(3390,563),(3526,583),(3680,606),(3878,632),(4070,666),(4107,672),(4172,680),(4308,697),(4430,719),(4580,740),(4734,765),(4904,790),(5112,819),(5177,829)]
def c667tree : CapTree := (.slab .leaf .leaf)
theorem c667 : PaidIndex 23 667 := by
  have sub : c667bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c667bounds.Sublist Caps67u1.bounds)
  exact c667tree.paid (domain := p67.wheel) (blocks := c667bounds) (fun c h => Caps67u1.sound c (sub h)) 23 667 (by decide +kernel)
def c668bounds : List (ℕ × ℕ) := [(3162,529),(3264,543),(3372,561),(3512,579),(3668,604),(3862,630),(3962,646),(3988,652),(4044,662),(4142,675),(4254,692),(4380,710),(4504,731),(4646,752),(4802,776),(4980,802),(5023,808)]
def c668tree : CapTree := (.slab .leaf .leaf)
theorem c668 : PaidIndex 23 668 := by
  have sub : c668bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c668bounds.Sublist Caps67u1.bounds)
  exact c668tree.paid (domain := p67.wheel) (blocks := c668bounds) (fun c h => Caps67u1.sound c (sub h)) 23 668 (by decide +kernel)
def c669bounds : List (ℕ × ℕ) := [(3136,522),(3240,540),(3348,558),(3500,576),(3660,602),(3862,630),(3872,631),(3912,638),(3998,654),(4082,668),(4200,682),(4334,702),(4458,725),(4626,745),(4794,774),(4873,785)]
def c669tree : CapTree := (.slab .leaf .leaf)
theorem c669 : PaidIndex 23 669 := by
  have sub : c669bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c669bounds.Sublist Caps67u1.bounds)
  exact c669tree.paid (domain := p67.wheel) (blocks := c669bounds) (fun c h => Caps67u1.sound c (sub h)) 23 669 (by decide +kernel)
def c670bounds : List (ℕ × ℕ) := [(3102,515),(3204,534),(3332,552),(3458,574),(3620,596),(3796,623),(3816,626),(3842,629),(3940,643),(4032,659),(4142,675),(4254,692),(4386,712),(4536,734),(4712,759),(4800,775)]
def c670tree : CapTree := (.slab .leaf .leaf)
theorem c670 : PaidIndex 23 670 := by
  have sub : c670bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c670bounds.Sublist Caps67u1.bounds)
  exact c670tree.paid (domain := p67.wheel) (blocks := c670bounds) (fun c h => Caps67u1.sound c (sub h)) 23 670 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨647, c647⟩,⟨648, c648⟩,⟨649, c649⟩,⟨650, c650⟩,⟨651, c651⟩,⟨652, c652⟩,⟨653, c653⟩,⟨654, c654⟩,⟨655, c655⟩,⟨656, c656⟩,⟨657, c657⟩,⟨658, c658⟩,⟨659, c659⟩,⟨660, c660⟩,⟨661, c661⟩,⟨662, c662⟩,⟨663, c663⟩,⟨664, c664⟩,⟨665, c665⟩,⟨666, c666⟩,⟨667, c667⟩,⟨668, c668⟩,⟨669, c669⟩,⟨670, c670⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part02
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part03
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c671bounds : List (ℕ × ℕ) := [(2928,488),(2948,492),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4710,758),(4728,764)]
def c671tree : CapTree := .leaf
theorem c671 : PaidIndex 23 671 := by
  have sub : c671bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c671bounds.Sublist Caps67u1.bounds)
  exact c671tree.paid (domain := p67.wheel) (blocks := c671bounds) (fun c h => Caps67u1.sound c (sub h)) 23 671 (by decide +kernel)
def c672bounds : List (ℕ × ℕ) := [(2934,489),(3054,508),(3158,528),(3282,546),(3422,568),(3578,592),(3620,596),(3652,601),(3700,608),(3792,622),(3908,637),(4020,657),(4156,676),(4314,699),(4458,725),(4588,742)]
def c672tree : CapTree := (.slab .leaf .leaf)
theorem c672 : PaidIndex 23 672 := by
  have sub : c672bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c672bounds.Sublist Caps67u1.bounds)
  exact c672tree.paid (domain := p67.wheel) (blocks := c672bounds) (fun c h => Caps67u1.sound c (sub h)) 23 672 (by decide +kernel)
def c673bounds : List (ℕ × ℕ) := [(2828,476),(2946,491),(3072,511),(3186,533),(3334,553),(3512,579),(3518,581),(3546,586),(3586,593),(3674,605),(3786,620),(3912,638),(4036,660),(4176,681),(4344,704),(4451,724)]
def c673tree : CapTree := (.slab .leaf .leaf)
theorem c673 : PaidIndex 23 673 := by
  have sub : c673bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c673bounds.Sublist Caps67u1.bounds)
  exact c673tree.paid (domain := p67.wheel) (blocks := c673bounds) (fun c h => Caps67u1.sound c (sub h)) 23 673 (by decide +kernel)
def c674bounds : List (ℕ × ℕ) := [(2750,464),(2846,479),(2972,495),(3110,517),(3246,541),(3400,565),(3444,571),(3462,575),(3542,585),(3638,599),(3750,615),(3890,634),(4026,658),(4176,681),(4319,700)]
def c674tree : CapTree := (.slab .leaf .leaf)
theorem c674 : PaidIndex 23 674 := by
  have sub : c674bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c674bounds.Sublist Caps67u1.bounds)
  exact c674tree.paid (domain := p67.wheel) (blocks := c674bounds) (fun c h => Caps67u1.sound c (sub h)) 23 674 (by decide +kernel)
def c675bounds : List (ℕ × ℕ) := [(2680,453),(2792,469),(2928,488),(3084,512),(3236,539),(3332,552),(3344,556),(3410,566),(3512,579),(3630,597),(3766,617),(3920,640),(4070,666),(4190,682)]
def c675tree : CapTree := (.slab .leaf .leaf)
theorem c675 : PaidIndex 23 675 := by
  have sub : c675bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c675bounds.Sublist Caps67u1.bounds)
  exact c675tree.paid (domain := p67.wheel) (blocks := c675bounds) (fun c h => Caps67u1.sound c (sub h)) 23 675 (by decide +kernel)
def c676bounds : List (ℕ × ℕ) := [(2536,431),(2556,433),(2586,437),(2604,442),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(4065,665)]
def c676tree : CapTree := .leaf
theorem c676 : PaidIndex 23 676 := by
  have sub : c676bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c676bounds.Sublist Caps67u1.bounds)
  exact c676tree.paid (domain := p67.wheel) (blocks := c676bounds) (fun c h => Caps67u1.sound c (sub h)) 23 676 (by decide +kernel)
def c677bounds : List (ℕ × ℕ) := [(2480,419),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(3944,644)]
def c677tree : CapTree := .leaf
theorem c677 : PaidIndex 23 677 := by
  have sub : c677bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c677bounds.Sublist Caps67u1.bounds)
  exact c677tree.paid (domain := p67.wheel) (blocks := c677bounds) (fun c h => Caps67u1.sound c (sub h)) 23 677 (by decide +kernel)
def c678bounds : List (ℕ × ℕ) := [(2406,407),(2440,411),(2466,417),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3827,627)]
def c678tree : CapTree := .leaf
theorem c678 : PaidIndex 23 678 := by
  have sub : c678bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c678bounds.Sublist Caps67u1.bounds)
  exact c678tree.paid (domain := p67.wheel) (blocks := c678bounds) (fun c h => Caps67u1.sound c (sub h)) 23 678 (by decide +kernel)
def c679bounds : List (ℕ × ℕ) := [(2330,396),(2352,399),(2376,403),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3108,516),(3182,532),(3278,545),(3372,561),(3504,577),(3648,600),(3713,611)]
def c679tree : CapTree := .leaf
theorem c679 : PaidIndex 23 679 := by
  have sub : c679bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c679bounds.Sublist Caps67u1.bounds)
  exact c679tree.paid (domain := p67.wheel) (blocks := c679bounds) (fun c h => Caps67u1.sound c (sub h)) 23 679 (by decide +kernel)
def c680bounds : List (ℕ × ℕ) := [(2260,386),(2284,388),(2312,392),(2330,396),(2360,400),(2386,405),(2430,409),(2466,417),(2490,423),(2506,427),(2532,430),(2562,434),(2594,439),(2630,445),(2670,451),(2712,458),(2762,465),(2820,474),(2892,484),(2982,496),(3072,511),(3156,527),(3246,541),(3347,556),(3458,574),(3586,593),(3603,594)]
def c680tree : CapTree := .leaf
theorem c680 : PaidIndex 23 680 := by
  have sub : c680bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c680bounds.Sublist Caps67u1.bounds)
  exact c680tree.paid (domain := p67.wheel) (blocks := c680bounds) (fun c h => Caps67u1.sound c (sub h)) 23 680 (by decide +kernel)
def c681bounds : List (ℕ × ℕ) := [(2274,387),(2376,403),(2483,420),(2598,440),(2722,460),(2792,469),(2804,472),(2874,481),(2972,495),(3084,512),(3180,531),(3290,548),(3410,566),(3495,576)]
def c681tree : CapTree := (.slab .leaf .leaf)
theorem c681 : PaidIndex 23 681 := by
  have sub : c681bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c681bounds.Sublist Caps67u1.bounds)
  exact c681tree.paid (domain := p67.wheel) (blocks := c681bounds) (fun c h => Caps67u1.sound c (sub h)) 23 681 (by decide +kernel)
def c682bounds : List (ℕ × ℕ) := [(2132,367),(2136,368),(2148,369),(2160,371),(2172,373),(2186,375),(2198,378),(2220,380),(2252,384),(2288,389),(2326,395),(2370,402),(2436,410),(2483,420),(2528,429),(2586,437),(2640,447),(2694,456),(2772,466),(2846,479),(2948,492),(3066,510),(3170,530),(3290,548),(3391,564)]
def c682tree : CapTree := .leaf
theorem c682 : PaidIndex 23 682 := by
  have sub : c682bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c682bounds.Sublist Caps67u1.bounds)
  exact c682tree.paid (domain := p67.wheel) (blocks := c682bounds) (fun c h => Caps67u1.sound c (sub h)) 23 682 (by decide +kernel)
def c683bounds : List (ℕ × ℕ) := [(2136,368),(2226,381),(2336,397),(2466,417),(2598,440),(2630,445),(2644,448),(2694,456),(2774,467),(2874,481),(2986,498),(3110,517),(3236,539),(3290,548)]
def c683tree : CapTree := (.slab .leaf .leaf)
theorem c683 : PaidIndex 23 683 := by
  have sub : c683bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c683bounds.Sublist Caps67u1.bounds)
  exact c683tree.paid (domain := p67.wheel) (blocks := c683bounds) (fun c h => Caps67u1.sound c (sub h)) 23 683 (by decide +kernel)
def c684bounds : List (ℕ × ℕ) := [(2072,359),(2160,371),(2274,387),(2406,407),(2536,431),(2562,434),(2568,435),(2636,446),(2716,459),(2816,473),(2940,490),(3084,512),(3192,534)]
def c684tree : CapTree := (.slab .leaf .leaf)
theorem c684 : PaidIndex 23 684 := by
  have sub : c684bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c684bounds.Sublist Caps67u1.bounds)
  exact c684tree.paid (domain := p67.wheel) (blocks := c684bounds) (fun c h => Caps67u1.sound c (sub h)) 23 684 (by decide +kernel)
def c685bounds : List (ℕ × ℕ) := [(2036,355),(2120,365),(2220,380),(2342,398),(2483,420),(2493,425),(2526,428),(2598,440),(2680,453),(2774,467),(2882,483),(3002,502),(3097,515)]
def c685tree : CapTree := (.slab .leaf .leaf)
theorem c685 : PaidIndex 23 685 := by
  have sub : c685bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c685bounds.Sublist Caps67u1.bounds)
  exact c685tree.paid (domain := p67.wheel) (blocks := c685bounds) (fun c h => Caps67u1.sound c (sub h)) 23 685 (by decide +kernel)
def c686bounds : List (ℕ × ℕ) := [(2010,350),(2086,361),(2178,374),(2310,391),(2454,414),(2457,416),(2484,422),(2556,433),(2636,446),(2722,460),(2826,475),(2952,493),(3051,508)]
def c686tree : CapTree := (.slab .leaf .leaf)
theorem c686 : PaidIndex 23 686 := by
  have sub : c686bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c686bounds.Sublist Caps67u1.bounds)
  exact c686tree.paid (domain := p67.wheel) (blocks := c686bounds) (fun c h => Caps67u1.sound c (sub h)) 23 686 (by decide +kernel)
def c687bounds : List (ℕ × ℕ) := [(1962,341),(2024,353),(2120,365),(2238,382),(2376,403),(2421,409),(2440,411),(2506,427),(2594,439),(2686,454),(2798,470),(2940,490),(3005,503)]
def c687tree : CapTree := (.slab .leaf .leaf)
theorem c687 : PaidIndex 23 687 := by
  have sub : c687bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c687bounds.Sublist Caps67u1.bounds)
  exact c687tree.paid (domain := p67.wheel) (blocks := c687bounds) (fun c h => Caps67u1.sound c (sub h)) 23 687 (by decide +kernel)
def c688bounds : List (ℕ × ℕ) := [(1898,332),(1966,342),(2034,354),(2132,367),(2252,384),(2351,399),(2360,400),(2450,413),(2528,429),(2614,443),(2712,458),(2826,475),(2916,487)]
def c688tree : CapTree := (.slab .leaf .leaf)
theorem c688 : PaidIndex 23 688 := by
  have sub : c688bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c688bounds.Sublist Caps67u1.bounds)
  exact c688tree.paid (domain := p67.wheel) (blocks := c688bounds) (fun c h => Caps67u1.sound c (sub h)) 23 688 (by decide +kernel)
def c689bounds : List (ℕ × ℕ) := [(1850,323),(1922,334),(1994,347),(2076,360),(2178,374),(2283,388),(2284,388),(2360,400),(2450,413),(2528,429),(2614,443),(2712,458),(2826,475),(2829,477)]
def c689tree : CapTree := (.slab .leaf .leaf)
theorem c689 : PaidIndex 23 689 := by
  have sub : c689bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c689bounds.Sublist Caps67u1.bounds)
  exact c689tree.paid (domain := p67.wheel) (blocks := c689bounds) (fun c h => Caps67u1.sound c (sub h)) 23 689 (by decide +kernel)
def c690bounds : List (ℕ × ℕ) := [(1802,314),(1872,326),(1944,338),(2016,351),(2116,364),(2198,378),(2217,380),(2260,386),(2336,397),(2436,410),(2526,428),(2618,444),(2722,460),(2745,463)]
def c690tree : CapTree := (.slab .leaf .leaf)
theorem c690 : PaidIndex 23 690 := by
  have sub : c690bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c690bounds.Sublist Caps67u1.bounds)
  exact c690tree.paid (domain := p67.wheel) (blocks := c690bounds) (fun c h => Caps67u1.sound c (sub h)) 23 690 (by decide +kernel)
def c691bounds : List (ℕ × ℕ) := [(1756,306),(1816,317),(1882,328),(1958,340),(2034,354),(2132,367),(2136,368),(2153,370),(2178,374),(2238,382),(2318,393),(2406,407),(2484,422),(2582,436),(2663,451)]
def c691tree : CapTree := (.slab .leaf .leaf)
theorem c691 : PaidIndex 23 691 := by
  have sub : c691bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c691bounds.Sublist Caps67u1.bounds)
  exact c691tree.paid (domain := p67.wheel) (blocks := c691bounds) (fun c h => Caps67u1.sound c (sub h)) 23 691 (by decide +kernel)
def c692bounds : List (ℕ × ℕ) := [(1700,298),(1764,308),(1824,319),(1892,330),(1970,343),(2060,357),(2091,362),(2100,362),(2148,369),(2198,378),(2274,387),(2360,400),(2456,415),(2552,432),(2584,437)]
def c692tree : CapTree := (.slab .leaf .leaf)
theorem c692 : PaidIndex 23 692 := by
  have sub : c692bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c692bounds.Sublist Caps67u1.bounds)
  exact c692tree.paid (domain := p67.wheel) (blocks := c692bounds) (fun c h => Caps67u1.sound c (sub h)) 23 692 (by decide +kernel)
def c693bounds : List (ℕ × ℕ) := [(1652,290),(1722,300),(1784,313),(1854,324),(1940,337),(2000,348),(2024,353),(2030,354),(2060,357),(2116,364),(2178,374),(2256,385),(2342,398),(2454,414),(2507,428)]
def c693tree : CapTree := (.slab .leaf .leaf)
theorem c693 : PaidIndex 23 693 := by
  have sub : c693bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c693bounds.Sublist Caps67u1.bounds)
  exact c693tree.paid (domain := p67.wheel) (blocks := c693bounds) (fun c h => Caps67u1.sound c (sub h)) 23 693 (by decide +kernel)
def c694bounds : List (ℕ × ℕ) := [(1602,283),(1672,292),(1750,305),(1824,319),(1898,332),(1956,339),(1972,344),(1992,346),(2024,353),(2064,358),(2120,365),(2186,375),(2274,387),(2376,403),(2432,410)]
def c694tree : CapTree := (.slab .leaf .leaf)
theorem c694 : PaidIndex 23 694 := by
  have sub : c694bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c694bounds.Sublist Caps67u1.bounds)
  exact c694tree.paid (domain := p67.wheel) (blocks := c694bounds) (fun c h => Caps67u1.sound c (sub h)) 23 694 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨671, c671⟩,⟨672, c672⟩,⟨673, c673⟩,⟨674, c674⟩,⟨675, c675⟩,⟨676, c676⟩,⟨677, c677⟩,⟨678, c678⟩,⟨679, c679⟩,⟨680, c680⟩,⟨681, c681⟩,⟨682, c682⟩,⟨683, c683⟩,⟨684, c684⟩,⟨685, c685⟩,⟨686, c686⟩,⟨687, c687⟩,⟨688, c688⟩,⟨689, c689⟩,⟨690, c690⟩,⟨691, c691⟩,⟨692, c692⟩,⟨693, c693⟩,⟨694, c694⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part03
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part04
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c695bounds : List (ℕ × ℕ) := [(1552,275),(1602,283),(1672,292),(1750,305),(1824,319),(1890,329),(1902,333),(1915,334),(1932,335),(1966,342),(2000,348),(2034,354),(2076,360),(2136,368),(2198,378),(2288,389),(2360,400)]
def c695tree : CapTree := (.slab .leaf .leaf)
theorem c695 : PaidIndex 23 695 := by
  have sub : c695bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c695bounds.Sublist Caps67u1.bounds)
  exact c695tree.paid (domain := p67.wheel) (blocks := c695bounds) (fun c h => Caps67u1.sound c (sub h)) 23 695 (by decide +kernel)
def c696bounds : List (ℕ × ℕ) := [(1500,262),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2050,356),(2126,366),(2220,380),(2290,390)]
def c696tree : CapTree := .leaf
theorem c696 : PaidIndex 23 696 := by
  have sub : c696bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c696bounds.Sublist Caps67u1.bounds)
  exact c696tree.paid (domain := p67.wheel) (blocks := c696bounds) (fun c h => Caps67u1.sound c (sub h)) 23 696 (by decide +kernel)
def c697bounds : List (ℕ × ℕ) := [(1460,255),(1496,261),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1726,301),(1764,308),(1806,315),(1850,323),(1892,330),(1944,338),(1994,347),(2050,356),(2126,366),(2220,380),(2222,381)]
def c697tree : CapTree := .leaf
theorem c697 : PaidIndex 23 697 := by
  have sub : c697bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c697bounds.Sublist Caps67u1.bounds)
  exact c697tree.paid (domain := p67.wheel) (blocks := c697bounds) (fun c h => Caps67u1.sound c (sub h)) 23 697 (by decide +kernel)
def c698bounds : List (ℕ × ℕ) := [(1422,248),(1460,255),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2148,369),(2156,371)]
def c698tree : CapTree := .leaf
theorem c698 : PaidIndex 23 698 := by
  have sub : c698bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c698bounds.Sublist Caps67u1.bounds)
  exact c698tree.paid (domain := p67.wheel) (blocks := c698bounds) (fun c h => Caps67u1.sound c (sub h)) 23 698 (by decide +kernel)
def c699bounds : List (ℕ × ℕ) := [(1376,241),(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1566,277),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1824,319),(1876,327),(1936,336),(1994,347),(2060,357),(2091,362)]
def c699tree : CapTree := .leaf
theorem c699 : PaidIndex 23 699 := by
  have sub : c699bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c699bounds.Sublist Caps67u1.bounds)
  exact c699tree.paid (domain := p67.wheel) (blocks := c699bounds) (fun c h => Caps67u1.sound c (sub h)) 23 699 (by decide +kernel)
def c700bounds : List (ℕ × ℕ) := [(1346,235),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1994,347),(2029,354)]
def c700tree : CapTree := .leaf
theorem c700 : PaidIndex 23 700 := by
  have sub : c700bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c700bounds.Sublist Caps67u1.bounds)
  exact c700tree.paid (domain := p67.wheel) (blocks := c700bounds) (fun c h => Caps67u1.sound c (sub h)) 23 700 (by decide +kernel)
def c701bounds : List (ℕ × ℕ) := [(1322,231),(1362,237),(1398,244),(1442,251),(1482,258),(1530,266),(1546,274),(1566,277),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1969,343)]
def c701tree : CapTree := .leaf
theorem c701 : PaidIndex 23 701 := by
  have sub : c701bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c701bounds.Sublist Caps67u1.bounds)
  exact c701tree.paid (domain := p67.wheel) (blocks := c701bounds) (fun c h => Caps67u1.sound c (sub h)) 23 701 (by decide +kernel)
def c702bounds : List (ℕ × ℕ) := [(1304,228),(1344,234),(1376,241),(1412,247),(1456,253),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1606,284),(1636,288),(1680,293),(1726,301),(1770,309),(1816,317),(1872,326),(1936,336),(1939,337)]
def c702tree : CapTree := .leaf
theorem c702 : PaidIndex 23 702 := by
  have sub : c702bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c702bounds.Sublist Caps67u1.bounds)
  exact c702tree.paid (domain := p67.wheel) (blocks := c702bounds) (fun c h => Caps67u1.sound c (sub h)) 23 702 (by decide +kernel)
def c703bounds : List (ℕ × ℕ) := [(1266,222),(1302,227),(1344,234),(1376,241),(1412,247),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1650,289),(1692,296),(1742,304),(1784,313),(1830,321),(1890,329),(1910,334)]
def c703tree : CapTree := .leaf
theorem c703 : PaidIndex 23 703 := by
  have sub : c703bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c703bounds.Sublist Caps67u1.bounds)
  exact c703tree.paid (domain := p67.wheel) (blocks := c703bounds) (fun c h => Caps67u1.sound c (sub h)) 23 703 (by decide +kernel)
def c704bounds : List (ℕ × ℕ) := [(1230,216),(1262,221),(1302,227),(1344,234),(1386,242),(1430,249),(1476,257),(1530,266),(1552,275),(1572,279),(1602,283),(1636,288),(1682,294),(1734,303),(1782,312),(1830,321),(1853,324)]
def c704tree : CapTree := .leaf
theorem c704 : PaidIndex 23 704 := by
  have sub : c704bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c704bounds.Sublist Caps67u1.bounds)
  exact c704tree.paid (domain := p67.wheel) (blocks := c704bounds) (fun c h => Caps67u1.sound c (sub h)) 23 704 (by decide +kernel)
def c705bounds : List (ℕ × ℕ) := [(1194,210),(1220,215),(1254,220),(1286,226),(1332,232),(1370,240),(1412,247),(1456,253),(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1756,306),(1798,314)]
def c705tree : CapTree := .leaf
theorem c705 : PaidIndex 23 705 := by
  have sub : c705bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c705bounds.Sublist Caps67u1.bounds)
  exact c705tree.paid (domain := p67.wheel) (blocks := c705bounds) (fun c h => Caps67u1.sound c (sub h)) 23 705 (by decide +kernel)
def c706bounds : List (ℕ × ℕ) := [(1164,205),(1194,210),(1220,215),(1254,220),(1286,226),(1332,232),(1370,240),(1412,247),(1460,255),(1502,263),(1535,267),(1566,277),(1590,282),(1630,287),(1682,294),(1734,303),(1745,305)]
def c706tree : CapTree := .leaf
theorem c706 : PaidIndex 23 706 := by
  have sub : c706bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c706bounds.Sublist Caps67u1.bounds)
  exact c706tree.paid (domain := p67.wheel) (blocks := c706bounds) (fun c h => Caps67u1.sound c (sub h)) 23 706 (by decide +kernel)
def c707bounds : List (ℕ × ℕ) := [(1124,199),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1430,249),(1488,259),(1535,267),(1568,278),(1606,284),(1652,290),(1693,297)]
def c707tree : CapTree := .leaf
theorem c707 : PaidIndex 23 707 := by
  have sub : c707bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c707bounds.Sublist Caps67u1.bounds)
  exact c707tree.paid (domain := p67.wheel) (blocks := c707bounds) (fun c h => Caps67u1.sound c (sub h)) 23 707 (by decide +kernel)
def c708bounds : List (ℕ × ℕ) := [(1098,194),(1122,198),(1148,203),(1180,207),(1212,213),(1248,219),(1286,226),(1332,232),(1376,241),(1430,249),(1488,259),(1535,267),(1568,278),(1606,284),(1642,289)]
def c708tree : CapTree := .leaf
theorem c708 : PaidIndex 23 708 := by
  have sub : c708bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c708bounds.Sublist Caps67u1.bounds)
  exact c708tree.paid (domain := p67.wheel) (blocks := c708bounds) (fun c h => Caps67u1.sound c (sub h)) 23 708 (by decide +kernel)
def c709bounds : List (ℕ × ℕ) := [(1068,189),(1092,193),(1122,198),(1148,203),(1186,208),(1220,215),(1262,221),(1314,229),(1362,237),(1412,247),(1470,256),(1530,266),(1566,277),(1594,283)]
def c709tree : CapTree := .leaf
theorem c709 : PaidIndex 23 709 := by
  have sub : c709bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c709bounds.Sublist Caps67u1.bounds)
  exact c709tree.paid (domain := p67.wheel) (blocks := c709bounds) (fun c h => Caps67u1.sound c (sub h)) 23 709 (by decide +kernel)
def c710bounds : List (ℕ × ℕ) := [(1026,184),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1535,267),(1546,274)]
def c710tree : CapTree := .leaf
theorem c710 : PaidIndex 23 710 := by
  have sub : c710bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c710bounds.Sublist Caps67u1.bounds)
  exact c710tree.paid (domain := p67.wheel) (blocks := c710bounds) (fun c h => Caps67u1.sound c (sub h)) 23 710 (by decide +kernel)
def c711bounds : List (ℕ × ℕ) := [(1008,179),(1022,183),(1046,186),(1070,190),(1098,194),(1124,199),(1152,204),(1190,209),(1230,216),(1268,223),(1320,230),(1370,240),(1430,249),(1490,260),(1500,262)]
def c711tree : CapTree := .leaf
theorem c711 : PaidIndex 23 711 := by
  have sub : c711bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c711bounds.Sublist Caps67u1.bounds)
  exact c711tree.paid (domain := p67.wheel) (blocks := c711bounds) (fun c h => Caps67u1.sound c (sub h)) 23 711 (by decide +kernel)
def c712bounds : List (ℕ × ℕ) := [(976,174),(994,177),(1016,181),(1036,185),(1056,188),(1084,192),(1116,197),(1148,203),(1190,209),(1230,216),(1278,224),(1332,232),(1386,242),(1448,252),(1455,253)]
def c712tree : CapTree := .leaf
theorem c712 : PaidIndex 23 712 := by
  have sub : c712bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c712bounds.Sublist Caps67u1.bounds)
  exact c712tree.paid (domain := p67.wheel) (blocks := c712bounds) (fun c h => Caps67u1.sound c (sub h)) 23 712 (by decide +kernel)
def c713bounds : List (ℕ × ℕ) := [(942,169),(966,172),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1116,197),(1148,203),(1190,209),(1232,217),(1284,225),(1344,234),(1404,245),(1412,247)]
def c713tree : CapTree := .leaf
theorem c713 : PaidIndex 23 713 := by
  have sub : c713bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c713bounds.Sublist Caps67u1.bounds)
  exact c713tree.paid (domain := p67.wheel) (blocks := c713bounds) (fun c h => Caps67u1.sound c (sub h)) 23 713 (by decide +kernel)
def c714bounds : List (ℕ × ℕ) := [(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1286,226),(1346,235),(1370,240)]
def c714tree : CapTree := .leaf
theorem c714 : PaidIndex 23 714 := by
  have sub : c714bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c714bounds.Sublist Caps67u1.bounds)
  exact c714tree.paid (domain := p67.wheel) (blocks := c714bounds) (fun c h => Caps67u1.sound c (sub h)) 23 714 (by decide +kernel)
def c715bounds : List (ℕ × ℕ) := [(890,161),(902,163),(912,165),(932,167),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1200,211),(1248,219),(1304,228),(1329,232)]
def c715tree : CapTree := .leaf
theorem c715 : PaidIndex 23 715 := by
  have sub : c715bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c715bounds.Sublist Caps67u1.bounds)
  exact c715tree.paid (domain := p67.wheel) (blocks := c715bounds) (fun c h => Caps67u1.sound c (sub h)) 23 715 (by decide +kernel)
def c716bounds : List (ℕ × ℕ) := [(866,157),(876,159),(890,161),(902,163),(912,165),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1130,200),(1180,207),(1232,217),(1286,226),(1290,227)]
def c716tree : CapTree := .leaf
theorem c716 : PaidIndex 23 716 := by
  have sub : c716bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c716bounds.Sublist Caps67u1.bounds)
  exact c716tree.paid (domain := p67.wheel) (blocks := c716bounds) (fun c h => Caps67u1.sound c (sub h)) 23 716 (by decide +kernel)
def c717bounds : List (ℕ × ℕ) := [(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(990,176),(1020,182),(1050,187),(1092,193),(1134,201),(1186,208),(1238,218),(1251,220)]
def c717tree : CapTree := .leaf
theorem c717 : PaidIndex 23 717 := by
  have sub : c717bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c717bounds.Sublist Caps67u1.bounds)
  exact c717tree.paid (domain := p67.wheel) (blocks := c717bounds) (fun c h => Caps67u1.sound c (sub h)) 23 717 (by decide +kernel)
def c718bounds : List (ℕ × ℕ) := [(842,153),(852,155),(866,157),(876,159),(890,161),(908,164),(932,167),(960,171),(994,177),(1022,183),(1056,188),(1098,194),(1136,202),(1190,209),(1233,218)]
def c718tree : CapTree := .leaf
theorem c718 : PaidIndex 23 718 := by
  have sub : c718bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c718bounds.Sublist Caps67u1.bounds)
  exact c718tree.paid (domain := p67.wheel) (blocks := c718bounds) (fun c h => Caps67u1.sound c (sub h)) 23 718 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨695, c695⟩,⟨696, c696⟩,⟨697, c697⟩,⟨698, c698⟩,⟨699, c699⟩,⟨700, c700⟩,⟨701, c701⟩,⟨702, c702⟩,⟨703, c703⟩,⟨704, c704⟩,⟨705, c705⟩,⟨706, c706⟩,⟨707, c707⟩,⟨708, c708⟩,⟨709, c709⟩,⟨710, c710⟩,⟨711, c711⟩,⟨712, c712⟩,⟨713, c713⟩,⟨714, c714⟩,⟨715, c715⟩,⟨716, c716⟩,⟨717, c717⟩,⟨718, c718⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part04
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part05
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c719bounds : List (ℕ × ℕ) := [(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1214,214)]
def c719tree : CapTree := .leaf
theorem c719 : PaidIndex 23 719 := by
  have sub : c719bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c719bounds.Sublist Caps67u1.bounds)
  exact c719tree.paid (domain := p67.wheel) (blocks := c719bounds) (fun c h => Caps67u1.sound c (sub h)) 23 719 (by decide +kernel)
def c720bounds : List (ℕ × ℕ) := [(800,145),(812,148),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1164,205),(1178,207)]
def c720tree : CapTree := .leaf
theorem c720 : PaidIndex 23 720 := by
  have sub : c720bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c720bounds.Sublist Caps67u1.bounds)
  exact c720tree.paid (domain := p67.wheel) (blocks := c720bounds) (fun c h => Caps67u1.sound c (sub h)) 23 720 (by decide +kernel)
def c721bounds : List (ℕ × ℕ) := [(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1143,203)]
def c721tree : CapTree := .leaf
theorem c721 : PaidIndex 23 721 := by
  have sub : c721bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c721bounds.Sublist Caps67u1.bounds)
  exact c721tree.paid (domain := p67.wheel) (blocks := c721bounds) (fun c h => Caps67u1.sound c (sub h)) 23 721 (by decide +kernel)
def c722bounds : List (ℕ × ℕ) := [(750,137),(762,139),(770,141),(788,143),(806,146),(816,149),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1106,195),(1109,196)]
def c722tree : CapTree := .leaf
theorem c722 : PaidIndex 23 722 := by
  have sub : c722bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c722bounds.Sublist Caps67u1.bounds)
  exact c722tree.paid (domain := p67.wheel) (blocks := c722bounds) (fun c h => Caps67u1.sound c (sub h)) 23 722 (by decide +kernel)
def c723bounds : List (ℕ × ℕ) := [(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1076,191)]
def c723tree : CapTree := .leaf
theorem c723 : PaidIndex 23 723 := by
  have sub : c723bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c723bounds.Sublist Caps67u1.bounds)
  exact c723tree.paid (domain := p67.wheel) (blocks := c723bounds) (fun c h => Caps67u1.sound c (sub h)) 23 723 (by decide +kernel)
def c724bounds : List (ℕ × ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(838,152),(852,155),(872,158),(900,162),(932,167),(968,173),(1008,179),(1044,186)]
def c724tree : CapTree := .leaf
theorem c724 : PaidIndex 23 724 := by
  have sub : c724bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c724bounds.Sublist Caps67u1.bounds)
  exact c724tree.paid (domain := p67.wheel) (blocks := c724bounds) (fun c h => Caps67u1.sound c (sub h)) 23 724 (by decide +kernel)
def c725bounds : List (ℕ × ℕ) := [(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(936,168),(976,174),(1013,181)]
def c725tree : CapTree := .leaf
theorem c725 : PaidIndex 23 725 := by
  have sub : c725bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c725bounds.Sublist Caps67u1.bounds)
  exact c725tree.paid (domain := p67.wheel) (blocks := c725bounds) (fun c h => Caps67u1.sound c (sub h)) 23 725 (by decide +kernel)
def c726bounds : List (ℕ × ℕ) := [(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(976,174),(983,176)]
def c726tree : CapTree := .leaf
theorem c726 : PaidIndex 23 726 := by
  have sub : c726bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c726bounds.Sublist Caps67u1.bounds)
  exact c726tree.paid (domain := p67.wheel) (blocks := c726bounds) (fun c h => Caps67u1.sound c (sub h)) 23 726 (by decide +kernel)
def c727bounds : List (ℕ × ℕ) := [(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(954,171)]
def c727tree : CapTree := .leaf
theorem c727 : PaidIndex 23 727 := by
  have sub : c727bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c727bounds.Sublist Caps67u1.bounds)
  exact c727tree.paid (domain := p67.wheel) (blocks := c727bounds) (fun c h => Caps67u1.sound c (sub h)) 23 727 (by decide +kernel)
def c728bounds : List (ℕ × ℕ) := [(630,116),(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(925,166)]
def c728tree : CapTree := .leaf
theorem c728 : PaidIndex 23 728 := by
  have sub : c728bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c728bounds.Sublist Caps67u1.bounds)
  exact c728tree.paid (domain := p67.wheel) (blocks := c728bounds) (fun c h => Caps67u1.sound c (sub h)) 23 728 (by decide +kernel)
def c729bounds : List (ℕ × ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(686,127),(692,128),(708,130),(726,133),(744,136),(762,139),(788,143),(812,148),(838,152),(866,157),(898,162)]
def c729tree : CapTree := .leaf
theorem c729 : PaidIndex 23 729 := by
  have sub : c729bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c729bounds.Sublist Caps67u1.bounds)
  exact c729tree.paid (domain := p67.wheel) (blocks := c729bounds) (fun c h => Caps67u1.sound c (sub h)) 23 729 (by decide +kernel)
def c730bounds : List (ℕ × ℕ) := [(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(871,158)]
def c730tree : CapTree := .leaf
theorem c730 : PaidIndex 23 730 := by
  have sub : c730bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c730bounds.Sublist Caps67u1.bounds)
  exact c730tree.paid (domain := p67.wheel) (blocks := c730bounds) (fun c h => Caps67u1.sound c (sub h)) 23 730 (by decide +kernel)
def c731bounds : List (ℕ × ℕ) := [(576,108),(586,109),(594,110),(600,112),(608,113),(620,115),(634,117),(648,119),(660,122),(672,124),(686,127),(702,129),(720,132),(744,136),(768,140),(800,145),(828,151),(845,154)]
def c731tree : CapTree := .leaf
theorem c731 : PaidIndex 23 731 := by
  have sub : c731bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c731bounds.Sublist Caps67u1.bounds)
  exact c731tree.paid (domain := p67.wheel) (blocks := c731bounds) (fun c h => Caps67u1.sound c (sub h)) 23 731 (by decide +kernel)
def c732bounds : List (ℕ × ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(818,150),(820,151)]
def c732tree : CapTree := .leaf
theorem c732 : PaidIndex 23 732 := by
  have sub : c732bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c732bounds.Sublist Caps67u1.bounds)
  exact c732tree.paid (domain := p67.wheel) (blocks := c732bounds) (fun c h => Caps67u1.sound c (sub h)) 23 732 (by decide +kernel)
def c733bounds : List (ℕ × ℕ) := [(554,104),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(796,145)]
def c733tree : CapTree := .leaf
theorem c733 : PaidIndex 23 733 := by
  have sub : c733bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c733bounds.Sublist Caps67u1.bounds)
  exact c733tree.paid (domain := p67.wheel) (blocks := c733bounds) (fun c h => Caps67u1.sound c (sub h)) 23 733 (by decide +kernel)
def c734bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(784,143)]
def c734tree : CapTree := .leaf
theorem c734 : PaidIndex 23 734 := by
  have sub : c734bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c734bounds.Sublist Caps67u1.bounds)
  exact c734tree.paid (domain := p67.wheel) (blocks := c734bounds) (fun c h => Caps67u1.sound c (sub h)) 23 734 (by decide +kernel)
def c735bounds : List (ℕ × ℕ) := [(534,100),(540,101),(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(772,142)]
def c735tree : CapTree := .leaf
theorem c735 : PaidIndex 23 735 := by
  have sub : c735bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c735bounds.Sublist Caps67u1.bounds)
  exact c735tree.paid (domain := p67.wheel) (blocks := c735bounds) (fun c h => Caps67u1.sound c (sub h)) 23 735 (by decide +kernel)
def c736bounds : List (ℕ × ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(749,137)]
def c736tree : CapTree := .leaf
theorem c736 : PaidIndex 23 736 := by
  have sub : c736bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c736bounds.Sublist Caps67u1.bounds)
  exact c736tree.paid (domain := p67.wheel) (blocks := c736bounds) (fun c h => Caps67u1.sound c (sub h)) 23 736 (by decide +kernel)
def c737bounds : List (ℕ × ℕ) := [(504,94),(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(727,134)]
def c737tree : CapTree := .leaf
theorem c737 : PaidIndex 23 737 := by
  have sub : c737bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c737bounds.Sublist Caps67u1.bounds)
  exact c737tree.paid (domain := p67.wheel) (blocks := c737bounds) (fun c h => Caps67u1.sound c (sub h)) 23 737 (by decide +kernel)
def c738bounds : List (ℕ × ℕ) := [(492,93),(504,94),(516,97),(524,99),(534,100),(546,102),(560,105),(566,107),(586,109),(600,112),(620,115),(648,119),(672,124),(702,129),(705,130)]
def c738tree : CapTree := .leaf
theorem c738 : PaidIndex 23 738 := by
  have sub : c738bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c738bounds.Sublist Caps67u1.bounds)
  exact c738tree.paid (domain := p67.wheel) (blocks := c738bounds) (fun c h => Caps67u1.sound c (sub h)) 23 738 (by decide +kernel)
def c739bounds : List (ℕ × ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(684,127)]
def c739tree : CapTree := .leaf
theorem c739 : PaidIndex 23 739 := by
  have sub : c739bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c739bounds.Sublist Caps67u1.bounds)
  exact c739tree.paid (domain := p67.wheel) (blocks := c739bounds) (fun c h => Caps67u1.sound c (sub h)) 23 739 (by decide +kernel)
def c740bounds : List (ℕ × ℕ) := [(462,88),(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(664,124)]
def c740tree : CapTree := .leaf
theorem c740 : PaidIndex 23 740 := by
  have sub : c740bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c740bounds.Sublist Caps67u1.bounds)
  exact c740tree.paid (domain := p67.wheel) (blocks := c740bounds) (fun c h => Caps67u1.sound c (sub h)) 23 740 (by decide +kernel)
def c741bounds : List (ℕ × ℕ) := [(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(644,119)]
def c741tree : CapTree := .leaf
theorem c741 : PaidIndex 23 741 := by
  have sub : c741bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c741bounds.Sublist Caps67u1.bounds)
  exact c741tree.paid (domain := p67.wheel) (blocks := c741bounds) (fun c h => Caps67u1.sound c (sub h)) 23 741 (by decide +kernel)
def c742bounds : List (ℕ × ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(625,116)]
def c742tree : CapTree := .leaf
theorem c742 : PaidIndex 23 742 := by
  have sub : c742bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c742bounds.Sublist Caps67u1.bounds)
  exact c742tree.paid (domain := p67.wheel) (blocks := c742bounds) (fun c h => Caps67u1.sound c (sub h)) 23 742 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨719, c719⟩,⟨720, c720⟩,⟨721, c721⟩,⟨722, c722⟩,⟨723, c723⟩,⟨724, c724⟩,⟨725, c725⟩,⟨726, c726⟩,⟨727, c727⟩,⟨728, c728⟩,⟨729, c729⟩,⟨730, c730⟩,⟨731, c731⟩,⟨732, c732⟩,⟨733, c733⟩,⟨734, c734⟩,⟨735, c735⟩,⟨736, c736⟩,⟨737, c737⟩,⟨738, c738⟩,⟨739, c739⟩,⟨740, c740⟩,⟨741, c741⟩,⟨742, c742⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part05
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part06
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c743bounds : List (ℕ × ℕ) := [(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(606,113)]
def c743tree : CapTree := .leaf
theorem c743 : PaidIndex 23 743 := by
  have sub : c743bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c743bounds.Sublist Caps67u1.bounds)
  exact c743tree.paid (domain := p67.wheel) (blocks := c743bounds) (fun c h => Caps67u1.sound c (sub h)) 23 743 (by decide +kernel)
def c744bounds : List (ℕ × ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(588,110)]
def c744tree : CapTree := .leaf
theorem c744 : PaidIndex 23 744 := by
  have sub : c744bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c744bounds.Sublist Caps67u1.bounds)
  exact c744tree.paid (domain := p67.wheel) (blocks := c744bounds) (fun c h => Caps67u1.sound c (sub h)) 23 744 (by decide +kernel)
def c745bounds : List (ℕ × ℕ) := [(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(571,108)]
def c745tree : CapTree := .leaf
theorem c745 : PaidIndex 23 745 := by
  have sub : c745bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c745bounds.Sublist Caps67u1.bounds)
  exact c745tree.paid (domain := p67.wheel) (blocks := c745bounds) (fun c h => Caps67u1.sound c (sub h)) 23 745 (by decide +kernel)
def c746bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(554,104)]
def c746tree : CapTree := .leaf
theorem c746 : PaidIndex 23 746 := by
  have sub : c746bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c746bounds.Sublist Caps67u1.bounds)
  exact c746tree.paid (domain := p67.wheel) (blocks := c746bounds) (fun c h => Caps67u1.sound c (sub h)) 23 746 (by decide +kernel)
def c747bounds : List (ℕ × ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(537,101)]
def c747tree : CapTree := .leaf
theorem c747 : PaidIndex 23 747 := by
  have sub : c747bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c747bounds.Sublist Caps67u1.bounds)
  exact c747tree.paid (domain := p67.wheel) (blocks := c747bounds) (fun c h => Caps67u1.sound c (sub h)) 23 747 (by decide +kernel)
def c748bounds : List (ℕ × ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(521,99)]
def c748tree : CapTree := .leaf
theorem c748 : PaidIndex 23 748 := by
  have sub : c748bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c748bounds.Sublist Caps67u1.bounds)
  exact c748tree.paid (domain := p67.wheel) (blocks := c748bounds) (fun c h => Caps67u1.sound c (sub h)) 23 748 (by decide +kernel)
def c749bounds : List (ℕ × ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(506,95)]
def c749tree : CapTree := .leaf
theorem c749 : PaidIndex 23 749 := by
  have sub : c749bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c749bounds.Sublist Caps67u1.bounds)
  exact c749tree.paid (domain := p67.wheel) (blocks := c749bounds) (fun c h => Caps67u1.sound c (sub h)) 23 749 (by decide +kernel)
def c750bounds : List (ℕ × ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(498,94)]
def c750tree : CapTree := .leaf
theorem c750 : PaidIndex 23 750 := by
  have sub : c750bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c750bounds.Sublist Caps67u1.bounds)
  exact c750tree.paid (domain := p67.wheel) (blocks := c750bounds) (fun c h => Caps67u1.sound c (sub h)) 23 750 (by decide +kernel)
def c751bounds : List (ℕ × ℕ) := [(350,67),(354,68),(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(491,93)]
def c751tree : CapTree := .leaf
theorem c751 : PaidIndex 23 751 := by
  have sub : c751bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c751bounds.Sublist Caps67u1.bounds)
  exact c751tree.paid (domain := p67.wheel) (blocks := c751bounds) (fun c h => Caps67u1.sound c (sub h)) 23 751 (by decide +kernel)
def c752bounds : List (ℕ × ℕ) := [(336,65),(346,66),(350,67),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90)]
def c752tree : CapTree := .leaf
theorem c752 : PaidIndex 23 752 := by
  have sub : c752bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c752bounds.Sublist Caps67u1.bounds)
  exact c752tree.paid (domain := p67.wheel) (blocks := c752bounds) (fun c h => Caps67u1.sound c (sub h)) 23 752 (by decide +kernel)
def c753bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(392,75),(398,77),(410,78),(422,80),(438,83),(450,86),(462,88)]
def c753tree : CapTree := .leaf
theorem c753 : PaidIndex 23 753 := by
  have sub : c753bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c753bounds.Sublist Caps67u1.bounds)
  exact c753tree.paid (domain := p67.wheel) (blocks := c753bounds) (fun c h => Caps67u1.sound c (sub h)) 23 753 (by decide +kernel)
def c754bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66),(354,68),(366,70),(378,72),(390,74),(398,77),(410,78),(426,81),(440,84),(448,86)]
def c754tree : CapTree := .leaf
theorem c754 : PaidIndex 23 754 := by
  have sub : c754bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c754bounds.Sublist Caps67u1.bounds)
  exact c754tree.paid (domain := p67.wheel) (blocks := c754bounds) (fun c h => Caps67u1.sound c (sub h)) 23 754 (by decide +kernel)
def c755bounds : List (ℕ × ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(410,78),(432,82),(435,83)]
def c755tree : CapTree := .leaf
theorem c755 : PaidIndex 23 755 := by
  have sub : c755bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c755bounds.Sublist Caps67u1.bounds)
  exact c755tree.paid (domain := p67.wheel) (blocks := c755bounds) (fun c h => Caps67u1.sound c (sub h)) 23 755 (by decide +kernel)
def c756bounds : List (ℕ × ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(420,79),(422,80)]
def c756tree : CapTree := .leaf
theorem c756 : PaidIndex 23 756 := by
  have sub : c756bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c756bounds.Sublist Caps67u1.bounds)
  exact c756tree.paid (domain := p67.wheel) (blocks := c756bounds) (fun c h => Caps67u1.sound c (sub h)) 23 756 (by decide +kernel)
def c757bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(380,73),(396,76),(409,78)]
def c757tree : CapTree := .leaf
theorem c757 : PaidIndex 23 757 := by
  have sub : c757bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c757bounds.Sublist Caps67u1.bounds)
  exact c757tree.paid (domain := p67.wheel) (blocks := c757bounds) (fun c h => Caps67u1.sound c (sub h)) 23 757 (by decide +kernel)
def c758bounds : List (ℕ × ℕ) := [(288,57),(296,58),(304,60),(310,61),(318,62),(330,64),(346,66),(366,70),(390,74),(397,77)]
def c758tree : CapTree := .leaf
theorem c758 : PaidIndex 23 758 := by
  have sub : c758bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c758bounds.Sublist Caps67u1.bounds)
  exact c758tree.paid (domain := p67.wheel) (blocks := c758bounds) (fun c h => Caps67u1.sound c (sub h)) 23 758 (by decide +kernel)
def c759bounds : List (ℕ × ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70),(385,74)]
def c759tree : CapTree := .leaf
theorem c759 : PaidIndex 23 759 := by
  have sub : c759bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c759bounds.Sublist Caps67u1.bounds)
  exact c759tree.paid (domain := p67.wheel) (blocks := c759bounds) (fun c h => Caps67u1.sound c (sub h)) 23 759 (by decide +kernel)
def c760bounds : List (ℕ × ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(374,72)]
def c760tree : CapTree := .leaf
theorem c760 : PaidIndex 23 760 := by
  have sub : c760bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c760bounds.Sublist Caps67u1.bounds)
  exact c760tree.paid (domain := p67.wheel) (blocks := c760bounds) (fun c h => Caps67u1.sound c (sub h)) 23 760 (by decide +kernel)
def c761bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(363,70)]
def c761tree : CapTree := .leaf
theorem c761 : PaidIndex 23 761 := by
  have sub : c761bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c761bounds.Sublist Caps67u1.bounds)
  exact c761tree.paid (domain := p67.wheel) (blocks := c761bounds) (fun c h => Caps67u1.sound c (sub h)) 23 761 (by decide +kernel)
def c762bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(352,68)]
def c762tree : CapTree := .leaf
theorem c762 : PaidIndex 23 762 := by
  have sub : c762bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c762bounds.Sublist Caps67u1.bounds)
  exact c762tree.paid (domain := p67.wheel) (blocks := c762bounds) (fun c h => Caps67u1.sound c (sub h)) 23 762 (by decide +kernel)
def c763bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(342,66)]
def c763tree : CapTree := .leaf
theorem c763 : PaidIndex 23 763 := by
  have sub : c763bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c763bounds.Sublist Caps67u1.bounds)
  exact c763tree.paid (domain := p67.wheel) (blocks := c763bounds) (fun c h => Caps67u1.sound c (sub h)) 23 763 (by decide +kernel)
def c764bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(332,65)]
def c764tree : CapTree := .leaf
theorem c764 : PaidIndex 23 764 := by
  have sub : c764bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c764bounds.Sublist Caps67u1.bounds)
  exact c764tree.paid (domain := p67.wheel) (blocks := c764bounds) (fun c h => Caps67u1.sound c (sub h)) 23 764 (by decide +kernel)
def c765bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(322,63)]
def c765tree : CapTree := .leaf
theorem c765 : PaidIndex 23 765 := by
  have sub : c765bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c765bounds.Sublist Caps67u1.bounds)
  exact c765tree.paid (domain := p67.wheel) (blocks := c765bounds) (fun c h => Caps67u1.sound c (sub h)) 23 765 (by decide +kernel)
def c766bounds : List (ℕ × ℕ) := [(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(288,57),(304,60),(317,62)]
def c766tree : CapTree := .leaf
theorem c766 : PaidIndex 23 766 := by
  have sub : c766bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c766bounds.Sublist Caps67u1.bounds)
  exact c766tree.paid (domain := p67.wheel) (blocks := c766bounds) (fun c h => Caps67u1.sound c (sub h)) 23 766 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨743, c743⟩,⟨744, c744⟩,⟨745, c745⟩,⟨746, c746⟩,⟨747, c747⟩,⟨748, c748⟩,⟨749, c749⟩,⟨750, c750⟩,⟨751, c751⟩,⟨752, c752⟩,⟨753, c753⟩,⟨754, c754⟩,⟨755, c755⟩,⟨756, c756⟩,⟨757, c757⟩,⟨758, c758⟩,⟨759, c759⟩,⟨760, c760⟩,⟨761, c761⟩,⟨762, c762⟩,⟨763, c763⟩,⟨764, c764⟩,⟨765, c765⟩,⟨766, c766⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part06
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part07
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c767bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(312,62)]
def c767tree : CapTree := .leaf
theorem c767 : PaidIndex 23 767 := by
  have sub : c767bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c767bounds.Sublist Caps67u1.bounds)
  exact c767tree.paid (domain := p67.wheel) (blocks := c767bounds) (fun c h => Caps67u1.sound c (sub h)) 23 767 (by decide +kernel)
def c768bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49),(260,52),(278,56),(300,59),(303,60)]
def c768tree : CapTree := .leaf
theorem c768 : PaidIndex 23 768 := by
  have sub : c768bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c768bounds.Sublist Caps67u1.bounds)
  exact c768tree.paid (domain := p67.wheel) (blocks := c768bounds) (fun c h => Caps67u1.sound c (sub h)) 23 768 (by decide +kernel)
def c769bounds : List (ℕ × ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(294,58)]
def c769tree : CapTree := .leaf
theorem c769 : PaidIndex 23 769 := by
  have sub : c769bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c769bounds.Sublist Caps67u1.bounds)
  exact c769tree.paid (domain := p67.wheel) (blocks := c769bounds) (fun c h => Caps67u1.sound c (sub h)) 23 769 (by decide +kernel)
def c770bounds : List (ℕ × ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(285,57)]
def c770tree : CapTree := .leaf
theorem c770 : PaidIndex 23 770 := by
  have sub : c770bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c770bounds.Sublist Caps67u1.bounds)
  exact c770tree.paid (domain := p67.wheel) (blocks := c770bounds) (fun c h => Caps67u1.sound c (sub h)) 23 770 (by decide +kernel)
def c771bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(277,56)]
def c771tree : CapTree := .leaf
theorem c771 : PaidIndex 23 771 := by
  have sub : c771bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c771bounds.Sublist Caps67u1.bounds)
  exact c771tree.paid (domain := p67.wheel) (blocks := c771bounds) (fun c h => Caps67u1.sound c (sub h)) 23 771 (by decide +kernel)
def c772bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(268,54)]
def c772tree : CapTree := .leaf
theorem c772 : PaidIndex 23 772 := by
  have sub : c772bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c772bounds.Sublist Caps67u1.bounds)
  exact c772tree.paid (domain := p67.wheel) (blocks := c772bounds) (fun c h => Caps67u1.sound c (sub h)) 23 772 (by decide +kernel)
def c773bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(246,50),(260,52)]
def c773tree : CapTree := .leaf
theorem c773 : PaidIndex 23 773 := by
  have sub : c773bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c773bounds.Sublist Caps67u1.bounds)
  exact c773tree.paid (domain := p67.wheel) (blocks := c773bounds) (fun c h => Caps67u1.sound c (sub h)) 23 773 (by decide +kernel)
def c774bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(253,52)]
def c774tree : CapTree := .leaf
theorem c774 : PaidIndex 23 774 := by
  have sub : c774bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c774bounds.Sublist Caps67u1.bounds)
  exact c774tree.paid (domain := p67.wheel) (blocks := c774bounds) (fun c h => Caps67u1.sound c (sub h)) 23 774 (by decide +kernel)
def c775bounds : List (ℕ × ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(245,50)]
def c775tree : CapTree := .leaf
theorem c775 : PaidIndex 23 775 := by
  have sub : c775bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c775bounds.Sublist Caps67u1.bounds)
  exact c775tree.paid (domain := p67.wheel) (blocks := c775bounds) (fun c h => Caps67u1.sound c (sub h)) 23 775 (by decide +kernel)
def c776bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(238,48)]
def c776tree : CapTree := .leaf
theorem c776 : PaidIndex 23 776 := by
  have sub : c776bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c776bounds.Sublist Caps67u1.bounds)
  exact c776tree.paid (domain := p67.wheel) (blocks := c776bounds) (fun c h => Caps67u1.sound c (sub h)) 23 776 (by decide +kernel)
def c777bounds : List (ℕ × ℕ) := [(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(230,47),(231,48)]
def c777tree : CapTree := .leaf
theorem c777 : PaidIndex 23 777 := by
  have sub : c777bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c777bounds.Sublist Caps67u1.bounds)
  exact c777tree.paid (domain := p67.wheel) (blocks := c777bounds) (fun c h => Caps67u1.sound c (sub h)) 23 777 (by decide +kernel)
def c778bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(224,47)]
def c778tree : CapTree := .leaf
theorem c778 : PaidIndex 23 778 := by
  have sub : c778bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c778bounds.Sublist Caps67u1.bounds)
  exact c778tree.paid (domain := p67.wheel) (blocks := c778bounds) (fun c h => Caps67u1.sound c (sub h)) 23 778 (by decide +kernel)
def c779bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(217,46)]
def c779tree : CapTree := .leaf
theorem c779 : PaidIndex 23 779 := by
  have sub : c779bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c779bounds.Sublist Caps67u1.bounds)
  exact c779tree.paid (domain := p67.wheel) (blocks := c779bounds) (fun c h => Caps67u1.sound c (sub h)) 23 779 (by decide +kernel)
def c780bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(211,44)]
def c780tree : CapTree := .leaf
theorem c780 : PaidIndex 23 780 := by
  have sub : c780bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c780bounds.Sublist Caps67u1.bounds)
  exact c780tree.paid (domain := p67.wheel) (blocks := c780bounds) (fun c h => Caps67u1.sound c (sub h)) 23 780 (by decide +kernel)
def c781bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(205,43)]
def c781tree : CapTree := .leaf
theorem c781 : PaidIndex 23 781 := by
  have sub : c781bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c781bounds.Sublist Caps67u1.bounds)
  exact c781tree.paid (domain := p67.wheel) (blocks := c781bounds) (fun c h => Caps67u1.sound c (sub h)) 23 781 (by decide +kernel)
def c782bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(202,43)]
def c782tree : CapTree := .leaf
theorem c782 : PaidIndex 23 782 := by
  have sub : c782bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c782bounds.Sublist Caps67u1.bounds)
  exact c782tree.paid (domain := p67.wheel) (blocks := c782bounds) (fun c h => Caps67u1.sound c (sub h)) 23 782 (by decide +kernel)
def c783bounds : List (ℕ × ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(199,42)]
def c783tree : CapTree := .leaf
theorem c783 : PaidIndex 23 783 := by
  have sub : c783bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c783bounds.Sublist Caps67u1.bounds)
  exact c783tree.paid (domain := p67.wheel) (blocks := c783bounds) (fun c h => Caps67u1.sound c (sub h)) 23 783 (by decide +kernel)
def c784bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(193,41)]
def c784tree : CapTree := .leaf
theorem c784 : PaidIndex 23 784 := by
  have sub : c784bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c784bounds.Sublist Caps67u1.bounds)
  exact c784tree.paid (domain := p67.wheel) (blocks := c784bounds) (fun c h => Caps67u1.sound c (sub h)) 23 784 (by decide +kernel)
def c785bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(187,40)]
def c785tree : CapTree := .leaf
theorem c785 : PaidIndex 23 785 := by
  have sub : c785bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c785bounds.Sublist Caps67u1.bounds)
  exact c785tree.paid (domain := p67.wheel) (blocks := c785bounds) (fun c h => Caps67u1.sound c (sub h)) 23 785 (by decide +kernel)
def c786bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(181,38)]
def c786tree : CapTree := .leaf
theorem c786 : PaidIndex 23 786 := by
  have sub : c786bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c786bounds.Sublist Caps67u1.bounds)
  exact c786tree.paid (domain := p67.wheel) (blocks := c786bounds) (fun c h => Caps67u1.sound c (sub h)) 23 786 (by decide +kernel)
def c787bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37)]
def c787tree : CapTree := .leaf
theorem c787 : PaidIndex 23 787 := by
  have sub : c787bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c787bounds.Sublist Caps67u1.bounds)
  exact c787tree.paid (domain := p67.wheel) (blocks := c787bounds) (fun c h => Caps67u1.sound c (sub h)) 23 787 (by decide +kernel)
def c788bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(171,37)]
def c788tree : CapTree := .leaf
theorem c788 : PaidIndex 23 788 := by
  have sub : c788bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c788bounds.Sublist Caps67u1.bounds)
  exact c788tree.paid (domain := p67.wheel) (blocks := c788bounds) (fun c h => Caps67u1.sound c (sub h)) 23 788 (by decide +kernel)
def c789bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(166,36)]
def c789tree : CapTree := .leaf
theorem c789 : PaidIndex 23 789 := by
  have sub : c789bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c789bounds.Sublist Caps67u1.bounds)
  exact c789tree.paid (domain := p67.wheel) (blocks := c789bounds) (fun c h => Caps67u1.sound c (sub h)) 23 789 (by decide +kernel)
def c790bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(158,34),(161,35)]
def c790tree : CapTree := .leaf
theorem c790 : PaidIndex 23 790 := by
  have sub : c790bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c790bounds.Sublist Caps67u1.bounds)
  exact c790tree.paid (domain := p67.wheel) (blocks := c790bounds) (fun c h => Caps67u1.sound c (sub h)) 23 790 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨767, c767⟩,⟨768, c768⟩,⟨769, c769⟩,⟨770, c770⟩,⟨771, c771⟩,⟨772, c772⟩,⟨773, c773⟩,⟨774, c774⟩,⟨775, c775⟩,⟨776, c776⟩,⟨777, c777⟩,⟨778, c778⟩,⟨779, c779⟩,⟨780, c780⟩,⟨781, c781⟩,⟨782, c782⟩,⟨783, c783⟩,⟨784, c784⟩,⟨785, c785⟩,⟨786, c786⟩,⟨787, c787⟩,⟨788, c788⟩,⟨789, c789⟩,⟨790, c790⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 24 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part07
namespace LegendreP2.Proofs.H25.WheelTables.WheelRow23Part08
open LegendreP2.Skeleton LegendreP2.Proofs.G25 WheelDomain FutureWheel37Sieve FutureWheel37Scaled WheelTables
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def c791bounds : List (ℕ × ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(156,33)]
def c791tree : CapTree := .leaf
theorem c791 : PaidIndex 23 791 := by
  have sub : c791bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c791bounds.Sublist Caps67u1.bounds)
  exact c791tree.paid (domain := p67.wheel) (blocks := c791bounds) (fun c h => Caps67u1.sound c (sub h)) 23 791 (by decide +kernel)
def c792bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(151,32)]
def c792tree : CapTree := .leaf
theorem c792 : PaidIndex 23 792 := by
  have sub : c792bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c792bounds.Sublist Caps67u1.bounds)
  exact c792tree.paid (domain := p67.wheel) (blocks := c792bounds) (fun c h => Caps67u1.sound c (sub h)) 23 792 (by decide +kernel)
def c793bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(147,32)]
def c793tree : CapTree := .leaf
theorem c793 : PaidIndex 23 793 := by
  have sub : c793bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c793bounds.Sublist Caps67u1.bounds)
  exact c793tree.paid (domain := p67.wheel) (blocks := c793bounds) (fun c h => Caps67u1.sound c (sub h)) 23 793 (by decide +kernel)
def c794bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(143,31)]
def c794tree : CapTree := .leaf
theorem c794 : PaidIndex 23 794 := by
  have sub : c794bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c794bounds.Sublist Caps67u1.bounds)
  exact c794tree.paid (domain := p67.wheel) (blocks := c794bounds) (fun c h => Caps67u1.sound c (sub h)) 23 794 (by decide +kernel)
def c795bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26),(126,27),(136,29),(138,30)]
def c795tree : CapTree := .leaf
theorem c795 : PaidIndex 23 795 := by
  have sub : c795bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c795bounds.Sublist Caps67u1.bounds)
  exact c795tree.paid (domain := p67.wheel) (blocks := c795bounds) (fun c h => Caps67u1.sound c (sub h)) 23 795 (by decide +kernel)
def c796bounds : List (ℕ × ℕ) := [(110,24),(120,26),(130,28),(134,29)]
def c796tree : CapTree := .leaf
theorem c796 : PaidIndex 23 796 := by
  have sub : c796bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c796bounds.Sublist Caps67u1.bounds)
  exact c796tree.paid (domain := p67.wheel) (blocks := c796bounds) (fun c h => Caps67u1.sound c (sub h)) 23 796 (by decide +kernel)
def c797bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(130,28)]
def c797tree : CapTree := .leaf
theorem c797 : PaidIndex 23 797 := by
  have sub : c797bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c797bounds.Sublist Caps67u1.bounds)
  exact c797tree.paid (domain := p67.wheel) (blocks := c797bounds) (fun c h => Caps67u1.sound c (sub h)) 23 797 (by decide +kernel)
def c798bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(128,28)]
def c798tree : CapTree := .leaf
theorem c798 : PaidIndex 23 798 := by
  have sub : c798bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c798bounds.Sublist Caps67u1.bounds)
  exact c798tree.paid (domain := p67.wheel) (blocks := c798bounds) (fun c h => Caps67u1.sound c (sub h)) 23 798 (by decide +kernel)
def c799bounds : List (ℕ × ℕ) := [(100,23),(110,24),(120,26),(126,27)]
def c799tree : CapTree := .leaf
theorem c799 : PaidIndex 23 799 := by
  have sub : c799bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c799bounds.Sublist Caps67u1.bounds)
  exact c799tree.paid (domain := p67.wheel) (blocks := c799bounds) (fun c h => Caps67u1.sound c (sub h)) 23 799 (by decide +kernel)
def c800bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(120,26),(123,27)]
def c800tree : CapTree := .leaf
theorem c800 : PaidIndex 23 800 := by
  have sub : c800bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c800bounds.Sublist Caps67u1.bounds)
  exact c800tree.paid (domain := p67.wheel) (blocks := c800bounds) (fun c h => Caps67u1.sound c (sub h)) 23 800 (by decide +kernel)
def c801bounds : List (ℕ × ℕ) := [(94,22),(100,23),(110,24),(119,26)]
def c801tree : CapTree := .leaf
theorem c801 : PaidIndex 23 801 := by
  have sub : c801bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c801bounds.Sublist Caps67u1.bounds)
  exact c801tree.paid (domain := p67.wheel) (blocks := c801bounds) (fun c h => Caps67u1.sound c (sub h)) 23 801 (by decide +kernel)
def c802bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(115,26)]
def c802tree : CapTree := .leaf
theorem c802 : PaidIndex 23 802 := by
  have sub : c802bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c802bounds.Sublist Caps67u1.bounds)
  exact c802tree.paid (domain := p67.wheel) (blocks := c802bounds) (fun c h => Caps67u1.sound c (sub h)) 23 802 (by decide +kernel)
def c803bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23),(110,24),(112,25)]
def c803tree : CapTree := .leaf
theorem c803 : PaidIndex 23 803 := by
  have sub : c803bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c803bounds.Sublist Caps67u1.bounds)
  exact c803tree.paid (domain := p67.wheel) (blocks := c803bounds) (fun c h => Caps67u1.sound c (sub h)) 23 803 (by decide +kernel)
def c891bounds : List (ℕ × ℕ) := [(9,4),(10,4)]
def c891tree : CapTree := (.slab (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf))) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))
theorem c891 : PaidIndex 23 891 := by
  have sub : c891bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c891bounds.Sublist Caps67u1.bounds)
  exact c891tree.paid (domain := p67.wheel) (blocks := c891bounds) (fun c h => Caps67u1.sound c (sub h)) 23 891 (by decide +kernel)
def c892bounds : List (ℕ × ℕ) := [(8,3),(9,4)]
def c892tree : CapTree := (.slab (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf (.slab .leaf .leaf))) .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf (.slab .leaf .leaf))) (.slab .leaf (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))) (.slab .leaf (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) .leaf)))) .leaf) (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))))) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf))) (.cut (.slab (.cut (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf))))) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf))) (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab .leaf (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf))))) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))))
theorem c892 : PaidIndex 23 892 := by
  have sub : c892bounds ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : c892bounds.Sublist Caps67u1.bounds)
  exact c892tree.paid (domain := p67.wheel) (blocks := c892bounds) (fun c h => Caps67u1.sound c (sub h)) 23 892 (by decide +kernel)
def entries : List { j : ℕ // PaidIndex 23 j } := [⟨791, c791⟩,⟨792, c792⟩,⟨793, c793⟩,⟨794, c794⟩,⟨795, c795⟩,⟨796, c796⟩,⟨797, c797⟩,⟨798, c798⟩,⟨799, c799⟩,⟨800, c800⟩,⟨801, c801⟩,⟨802, c802⟩,⟨803, c803⟩,⟨891, c891⟩,⟨892, c892⟩]
def batch : PaidBatch 23 := PaidBatch.ofList entries (·.val) (fun x _ => x.property)
theorem count_paid : batch.indices.card = 15 := by decide +kernel
#print axioms batch
end LegendreP2.Proofs.H25.WheelTables.WheelRow23Part08
