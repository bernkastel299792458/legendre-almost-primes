import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2096 := priorityStep (32992713333333333333333377/37440000000000000000000000) (264136113333333333333333683/299520000000000000000000000) 1152255488185000000 213592000000 736280405000000
private def c2096g0Quotes : List (ℕ×ℕ) := [(15,1650),(20,1654),(8,1658),(5,1662),(6,1665),(10,1668),(8,1671),(3,1673),(1,1676),(12,1677),(14,1679),(3,1680),(9,1682),(2,1683),(5,1685),(0,1687)]
private def c2096g0 := absTableU 2 5486 c2096g0Quotes
private theorem c2096g0OK : p67.wheel.CapTable c2096g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5486 c2096g0Quotes (by decide +kernel)
private def c2096g1Quotes : List (ℕ×ℕ) := [(6,1689),(10,1692),(3,1694),(12,1696),(4,1697),(12,1698),(1,1702),(12,1704),(5,1709),(1,1712),(6,1713),(1,1716),(1,1717),(15,1718),(14,1720),(0,1722)]
private def c2096g1 := absTableU 2 5630 c2096g1Quotes
private theorem c2096g1OK : p67.wheel.CapTable c2096g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5630 c2096g1Quotes (by decide +kernel)
private def c2096g2Quotes : List (ℕ×ℕ) := [(1,1724),(1,1725),(20,1726),(4,1732),(6,1733),(14,1735),(11,1738),(5,1741),(3,1744),(23,1746),(1,1751),(1,1752),(4,1753),(4,1754),(2,1755),(0,1757)]
private def c2096g2 := absTableU 2 5753 c2096g2Quotes
private theorem c2096g2OK : p67.wheel.CapTable c2096g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5753 c2096g2Quotes (by decide +kernel)
private def c2096g3Quotes : List (ℕ×ℕ) := [(0,1762),(16,1763),(8,1768),(11,1770),(1,1771),(1,1772),(30,1773),(10,1780),(4,1783),(1,1784),(16,1786),(34,1788),(9,1796),(7,1799),(26,1801),(0,1808)]
private def c2096g3 := absTableU 2 5886 c2096g3Quotes
private theorem c2096g3OK : p67.wheel.CapTable c2096g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5886 c2096g3Quotes (by decide +kernel)
private def c2096g4Quotes : List (ℕ×ℕ) := [(14,1813),(0,1819),(15,1820),(0,1825)]
private def c2096g4 := absTableU 2 6091 c2096g4Quotes
private theorem c2096g4OK : p67.wheel.CapTable c2096g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6091 c2096g4Quotes (by decide +kernel)
def box2096 := ((c2096g0 ++ c2096g1) ++ (c2096g2 ++ (c2096g3 ++ c2096g4)))
theorem paid2096 : PrimeHeightJob row job step2096 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2096g0OK c2096g1OK) (PhysicalCap.append c2096g2OK (PhysicalCap.append c2096g3OK c2096g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2096 rfl (by decide +kernel) (by decide +kernel)
def step2098 := priorityStep (264136113333333333333333683/299520000000000000000000000) (1762203466666666666666669/1996800000000000000000000) 1145504518211000000 213120000000 735738695000000
private def c2098g0Quotes : List (ℕ×ℕ) := [(9,1539),(22,1543),(26,1546),(2,1552),(9,1553),(22,1557),(5,1562),(0,1563),(7,1564),(8,1569),(4,1571),(2,1573),(3,1574),(5,1576),(4,1577),(0,1578)]
private def c2098g0 := absTableU 2 5085 c2098g0Quotes
private theorem c2098g0OK : p67.wheel.CapTable c2098g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5085 c2098g0Quotes (by decide +kernel)
private def c2098g1Quotes : List (ℕ×ℕ) := [(3,1579),(2,1580),(15,1582),(13,1584),(2,1587),(2,1588),(5,1589),(0,1591),(13,1592),(2,1594),(0,1595),(2,1596),(17,1598),(1,1601),(0,1602),(0,1603)]
private def c2098g1 := absTableU 2 5231 c2098g1Quotes
private theorem c2098g1OK : p67.wheel.CapTable c2098g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5231 c2098g1Quotes (by decide +kernel)
private def c2098g2Quotes : List (ℕ×ℕ) := [(12,1605),(4,1608),(4,1609),(6,1611),(0,1612),(1,1613),(8,1614),(0,1617),(3,1619),(4,1620),(5,1622),(2,1624),(11,1625),(1,1628),(0,1629),(0,1630)]
private def c2098g2 := absTableU 2 5328 c2098g2Quotes
private theorem c2098g2OK : p67.wheel.CapTable c2098g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5328 c2098g2Quotes (by decide +kernel)
private def c2098g3Quotes : List (ℕ×ℕ) := [(0,1633),(5,1634),(7,1635),(1,1636),(6,1637),(2,1638),(2,1639),(4,1640),(10,1641),(3,1643),(1,1645),(14,1646),(0,1649),(0,1650),(12,1651),(0,1653)]
private def c2098g3 := absTableU 2 5418 c2098g3Quotes
private theorem c2098g3OK : p67.wheel.CapTable c2098g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5418 c2098g3Quotes (by decide +kernel)
private def c2098g4Quotes : List (ℕ×ℕ) := [(2,1654),(12,1655),(4,1657),(4,1658),(3,1660),(3,1662),(6,1664),(1,1667),(10,1668),(8,1671),(0,1673),(2,1674),(1,1676),(9,1677),(31,1678),(0,1683)]
private def c2098g4 := absTableU 2 5502 c2098g4Quotes
private theorem c2098g4OK : p67.wheel.CapTable c2098g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5502 c2098g4Quotes (by decide +kernel)
private def c2098g5Quotes : List (ℕ×ℕ) := [(15,1684),(21,1689),(6,1696),(29,1697),(0,1707)]
private def c2098g5 := absTableU 2 5614 c2098g5Quotes
private theorem c2098g5OK : p67.wheel.CapTable c2098g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5614 c2098g5Quotes (by decide +kernel)
def box2098 := ((c2098g0 ++ (c2098g1 ++ c2098g2)) ++ (c2098g3 ++ (c2098g4 ++ c2098g5)))
theorem paid2098 : PrimeHeightJob row job step2098 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2098g0OK (PhysicalCap.append c2098g1OK c2098g2OK)) (PhysicalCap.append c2098g3OK (PhysicalCap.append c2098g4OK c2098g5OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2098 rfl (by decide +kernel) (by decide +kernel)
def step2100 := priorityStep (1762203466666666666666669/1996800000000000000000000) (264524926666666666666667017/299520000000000000000000000) 1141816566328000000 212651000000 735197782000000
private def c2100g0Quotes : List (ℕ×ℕ) := [(14,1440),(1,1443),(14,1444),(15,1448),(1,1452),(23,1453),(7,1457),(9,1459),(14,1463),(4,1465),(1,1466),(5,1467),(5,1470),(5,1473),(5,1475),(0,1478)]
private def c2100g0 := absTableU 2 4726 c2100g0Quotes
private theorem c2100g0OK : p67.wheel.CapTable c2100g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4726 c2100g0Quotes (by decide +kernel)
private def c2100g1Quotes : List (ℕ×ℕ) := [(5,1479),(0,1481),(16,1482),(2,1483),(4,1484),(1,1485),(5,1486),(4,1488),(6,1490),(5,1492),(7,1493),(2,1494),(5,1495),(2,1497),(0,1498),(0,1500)]
private def c2100g1 := absTableU 2 4866 c2100g1Quotes
private theorem c2100g1OK : p67.wheel.CapTable c2100g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4866 c2100g1Quotes (by decide +kernel)
private def c2100g2Quotes : List (ℕ×ℕ) := [(0,1501),(1,1502),(4,1503),(1,1504),(1,1505),(9,1506),(1,1508),(2,1509),(3,1510),(2,1512),(1,1514),(14,1515),(3,1516),(1,1517),(0,1518),(0,1519)]
private def c2100g2 := absTableU 2 4950 c2100g2Quotes
private theorem c2100g2OK : p67.wheel.CapTable c2100g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4950 c2100g2Quotes (by decide +kernel)
private def c2100g3Quotes : List (ℕ×ℕ) := [(8,1520),(7,1522),(0,1524),(3,1525),(7,1526),(13,1527),(5,1530),(2,1532),(2,1533),(14,1534),(2,1538),(2,1539),(0,1540),(5,1541),(1,1543),(0,1544)]
private def c2100g3 := absTableU 2 5011 c2100g3Quotes
private theorem c2100g3OK : p67.wheel.CapTable c2100g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5011 c2100g3Quotes (by decide +kernel)
private def c2100g4Quotes : List (ℕ×ℕ) := [(5,1548),(16,1550),(2,1553),(16,1555),(4,1559),(13,1560),(3,1563),(4,1565),(8,1569),(7,1571),(17,1574),(9,1579),(18,1583),(24,1586),(0,1594)]
private def c2100g4 := absTableU 2 5125 c2100g4Quotes
private theorem c2100g4OK : p67.wheel.CapTable c2100g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5125 c2100g4Quotes (by decide +kernel)
def box2100 := ((c2100g0 ++ c2100g1) ++ (c2100g2 ++ (c2100g3 ++ c2100g4)))
theorem paid2100 : PrimeHeightJob row job step2100 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2100g0OK c2100g1OK) (PhysicalCap.append c2100g2OK (PhysicalCap.append c2100g3OK c2100g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2100 rfl (by decide +kernel) (by decide +kernel)
def step2102 := priorityStep (264524926666666666666667017/299520000000000000000000000) (66179833333333333333333421/74880000000000000000000000) 1138194374521000000 212182000000 734657663000000
private def c2102g0Quotes : List (ℕ×ℕ) := [(12,1347),(4,1350),(12,1353),(1,1356),(5,1357),(12,1359),(5,1362),(2,1363),(7,1365),(2,1367),(6,1368),(4,1369),(7,1371),(2,1373),(6,1374),(0,1375)]
private def c2102g0 := absTableU 2 4398 c2102g0Quotes
private theorem c2102g0OK : p67.wheel.CapTable c2102g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4398 c2102g0Quotes (by decide +kernel)
private def c2102g1Quotes : List (ℕ×ℕ) := [(7,1377),(0,1379),(1,1380),(2,1381),(6,1382),(1,1384),(0,1385),(1,1386),(2,1387),(5,1388),(2,1389),(0,1390),(15,1391),(3,1392),(4,1394),(0,1395)]
private def c2102g1 := absTableU 2 4507 c2102g1Quotes
private theorem c2102g1OK : p67.wheel.CapTable c2102g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4507 c2102g1Quotes (by decide +kernel)
private def c2102g2Quotes : List (ℕ×ℕ) := [(2,1396),(2,1397),(2,1398),(5,1399),(4,1401),(1,1403),(8,1404),(13,1406),(0,1407),(1,1408),(6,1409),(2,1411),(11,1413),(8,1416),(2,1417),(0,1419)]
private def c2102g2 := absTableU 2 4578 c2102g2Quotes
private theorem c2102g2OK : p67.wheel.CapTable c2102g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4578 c2102g2Quotes (by decide +kernel)
private def c2102g3Quotes : List (ℕ×ℕ) := [(0,1421),(6,1422),(12,1425),(1,1427),(1,1428),(8,1429),(6,1431),(1,1432),(5,1433),(2,1435),(6,1437),(6,1438),(12,1441),(1,1443),(5,1444),(0,1445)]
private def c2102g3 := absTableU 2 4662 c2102g3Quotes
private theorem c2102g3OK : p67.wheel.CapTable c2102g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4662 c2102g3Quotes (by decide +kernel)
private def c2102g4Quotes : List (ℕ×ℕ) := [(1,1447),(13,1448),(3,1451),(18,1453),(4,1456),(7,1457),(2,1459),(6,1460),(5,1463),(21,1465),(1,1470),(11,1472),(37,1476),(11,1485),(0,1490)]
private def c2102g4 := absTableU 2 4756 c2102g4Quotes
private theorem c2102g4OK : p67.wheel.CapTable c2102g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4756 c2102g4Quotes (by decide +kernel)
def box2102 := ((c2102g0 ++ c2102g1) ++ (c2102g2 ++ (c2102g3 ++ c2102g4)))
theorem paid2102 : PrimeHeightJob row job step2102 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2102g0OK c2102g1OK) (PhysicalCap.append c2102g2OK (PhysicalCap.append c2102g3OK c2102g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2102 rfl (by decide +kernel) (by decide +kernel)
def step2104 := priorityStep (66179833333333333333333421/74880000000000000000000000) (2264220000000000000000003/2560000000000000000000000) 1133588201654000000 211715000000 734118337000000
private def c2104g0Quotes : List (ℕ×ℕ) := [(19,1259),(6,1263),(8,1265),(9,1269),(5,1272),(1,1273),(0,1274),(5,1275),(13,1276),(3,1278),(10,1279),(4,1282),(1,1284),(10,1285),(1,1287),(0,1288)]
private def c2104g0 := absTableU 2 4083 c2104g0Quotes
private theorem c2104g0OK : p67.wheel.CapTable c2104g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4083 c2104g0Quotes (by decide +kernel)
private def c2104g1Quotes : List (ℕ×ℕ) := [(1,1290),(11,1291),(0,1293),(5,1294),(0,1296),(1,1297),(1,1298),(8,1299),(1,1301),(2,1302),(3,1303),(0,1304),(1,1305),(0,1306),(10,1307),(0,1308)]
private def c2104g1 := absTableU 2 4201 c2104g1Quotes
private theorem c2104g1OK : p67.wheel.CapTable c2104g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4201 c2104g1Quotes (by decide +kernel)
private def c2104g2Quotes : List (ℕ×ℕ) := [(1,1310),(1,1311),(14,1312),(3,1313),(4,1314),(1,1315),(7,1316),(2,1318),(10,1320),(5,1324),(8,1325),(7,1327),(7,1329),(8,1331),(5,1334),(0,1337)]
private def c2104g2 := absTableU 2 4268 c2104g2Quotes
private theorem c2104g2OK : p67.wheel.CapTable c2104g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4268 c2104g2Quotes (by decide +kernel)
private def c2104g3Quotes : List (ℕ×ℕ) := [(1,1340),(14,1341),(2,1344),(5,1345),(4,1348),(4,1349),(1,1350),(3,1351),(10,1354),(0,1355),(1,1356),(3,1357),(12,1358),(1,1361),(7,1362),(0,1364)]
private def c2104g3 := absTableU 2 4375 c2104g3Quotes
private theorem c2104g3OK : p67.wheel.CapTable c2104g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4375 c2104g3Quotes (by decide +kernel)
private def c2104g4Quotes : List (ℕ×ℕ) := [(7,1365),(3,1367),(11,1369),(6,1372),(2,1373),(6,1374),(6,1375),(17,1377),(2,1383),(10,1384),(22,1389),(0,1392)]
private def c2104g4 := absTableU 2 4459 c2104g4Quotes
private theorem c2104g4OK : p67.wheel.CapTable c2104g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4459 c2104g4Quotes (by decide +kernel)
def box2104 := ((c2104g0 ++ c2104g1) ++ (c2104g2 ++ (c2104g3 ++ c2104g4)))
theorem paid2104 : PrimeHeightJob row job step2104 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2104g0OK c2104g1OK) (PhysicalCap.append c2104g2OK (PhysicalCap.append c2104g3OK c2104g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2104 rfl (by decide +kernel) (by decide +kernel)
def step2106 := priorityStep (2264220000000000000000003/2560000000000000000000000) (132554073333333333333333509/149760000000000000000000000) 1128326374562000000 211249000000 733579803000000
private def c2106g0Quotes : List (ℕ×ℕ) := [(13,1177),(19,1182),(0,1186),(14,1187),(10,1192),(0,1196),(2,1197),(4,1198),(12,1199),(1,1200),(0,1201),(1,1202),(11,1203),(2,1206),(5,1207),(0,1208)]
private def c2106g0 := absTableU 2 3803 c2106g0Quotes
private theorem c2106g0OK : p67.wheel.CapTable c2106g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3803 c2106g0Quotes (by decide +kernel)
private def c2106g1Quotes : List (ℕ×ℕ) := [(3,1210),(5,1211),(1,1212),(3,1213),(5,1215),(1,1216),(6,1217),(1,1218),(2,1219),(6,1220),(8,1221),(1,1223),(8,1224),(2,1226),(2,1227),(0,1228)]
private def c2106g1 := absTableU 2 3918 c2106g1Quotes
private theorem c2106g1OK : p67.wheel.CapTable c2106g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3918 c2106g1Quotes (by decide +kernel)
private def c2106g2Quotes : List (ℕ×ℕ) := [(3,1229),(1,1232),(9,1234),(9,1236),(0,1239),(10,1240),(0,1243),(5,1244),(1,1247),(8,1248),(2,1250),(1,1251),(4,1252),(7,1253),(7,1255),(0,1257)]
private def c2106g2 := absTableU 2 3994 c2106g2Quotes
private theorem c2106g2OK : p67.wheel.CapTable c2106g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3994 c2106g2Quotes (by decide +kernel)
private def c2106g3Quotes : List (ℕ×ℕ) := [(12,1259),(2,1260),(3,1262),(1,1263),(7,1264),(2,1267),(2,1268),(0,1269),(14,1270),(2,1273),(5,1275),(7,1276),(15,1277),(4,1281),(4,1282),(0,1284)]
private def c2106g3 := absTableU 2 4083 c2106g3Quotes
private theorem c2106g3OK : p67.wheel.CapTable c2106g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4083 c2106g3Quotes (by decide +kernel)
private def c2106g4Quotes : List (ℕ×ℕ) := [(9,1286),(6,1289),(12,1291),(0,1294),(20,1295),(0,1302)]
private def c2106g4 := absTableU 2 4186 c2106g4Quotes
private theorem c2106g4OK : p67.wheel.CapTable c2106g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4186 c2106g4Quotes (by decide +kernel)
def box2106 := ((c2106g0 ++ c2106g1) ++ (c2106g2 ++ (c2106g3 ++ c2106g4)))
theorem paid2106 : PrimeHeightJob row job step2106 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2106g0OK c2106g1OK) (PhysicalCap.append c2106g2OK (PhysicalCap.append c2106g3OK c2106g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2106 rfl (by decide +kernel) (by decide +kernel)
def step2108 := priorityStep (132554073333333333333333509/149760000000000000000000000) (53060510666666666666666737/59904000000000000000000000) 1125030328968000000 210785000000 733042058000000
private def c2108g0Quotes : List (ℕ×ℕ) := [(4,1102),(6,1104),(5,1106),(1,1108),(2,1109),(1,1110),(14,1111),(6,1114),(0,1115),(14,1116),(1,1119),(1,1120),(1,1121),(9,1122),(0,1126),(0,1127)]
private def c2108g0 := absTableU 2 3538 c2108g0Quotes
private theorem c2108g0OK : p67.wheel.CapTable c2108g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3538 c2108g0Quotes (by decide +kernel)
private def c2108g1Quotes : List (ℕ×ℕ) := [(1,1128),(8,1129),(2,1130),(8,1131),(2,1133),(1,1134),(5,1135),(1,1136),(4,1137),(0,1138),(6,1139),(2,1140),(3,1141),(0,1142),(1,1143),(0,1144)]
private def c2108g1 := absTableU 2 3619 c2108g1Quotes
private theorem c2108g1OK : p67.wheel.CapTable c2108g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3619 c2108g1Quotes (by decide +kernel)
private def c2108g2Quotes : List (ℕ×ℕ) := [(16,1145),(11,1146),(1,1148),(0,1150),(1,1151),(2,1152),(0,1153),(4,1154),(6,1155),(2,1157),(1,1158),(2,1159),(6,1160),(4,1161),(0,1163),(0,1164)]
private def c2108g2 := absTableU 2 3680 c2108g2Quotes
private theorem c2108g2OK : p67.wheel.CapTable c2108g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3680 c2108g2Quotes (by decide +kernel)
private def c2108g3Quotes : List (ℕ×ℕ) := [(2,1165),(2,1166),(23,1167),(0,1169),(1,1170),(2,1171),(0,1172),(7,1173),(16,1174),(3,1181),(11,1183),(5,1184),(0,1186),(2,1187),(4,1189),(0,1190)]
private def c2108g3 := absTableU 2 3753 c2108g3Quotes
private theorem c2108g3OK : p67.wheel.CapTable c2108g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3753 c2108g3Quotes (by decide +kernel)
private def c2108g4Quotes : List (ℕ×ℕ) := [(2,1192),(7,1194),(0,1196),(7,1197),(12,1199),(4,1200),(7,1203),(9,1205),(8,1208),(9,1210),(9,1212),(0,1216)]
private def c2108g4 := absTableU 2 3853 c2108g4Quotes
private theorem c2108g4OK : p67.wheel.CapTable c2108g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3853 c2108g4Quotes (by decide +kernel)
def box2108 := ((c2108g0 ++ c2108g1) ++ (c2108g2 ++ (c2108g3 ++ c2108g4)))
theorem paid2108 : PrimeHeightJob row job step2108 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2108g0OK c2108g1OK) (PhysicalCap.append c2108g2OK (PhysicalCap.append c2108g3OK c2108g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2108 rfl (by decide +kernel) (by decide +kernel)
def step2110 := priorityStep (53060510666666666666666737/59904000000000000000000000) (2765593333333333333333337/3120000000000000000000000) 1119594802101000000 210322000000 732505101000000
private def c2110g0Quotes : List (ℕ×ℕ) := [(8,1029),(11,1032),(6,1034),(1,1036),(14,1038),(7,1042),(6,1046),(3,1047),(1,1048),(11,1049),(0,1050),(1,1051),(4,1052),(1,1053),(2,1054),(0,1055)]
private def c2110g0 := absTableU 2 3282 c2110g0Quotes
private theorem c2110g0OK : p67.wheel.CapTable c2110g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3282 c2110g0Quotes (by decide +kernel)
private def c2110g1Quotes : List (ℕ×ℕ) := [(0,1056),(1,1057),(8,1058),(2,1059),(0,1060),(4,1061),(5,1062),(2,1065),(1,1066),(3,1067),(4,1068),(1,1069),(7,1070),(2,1072),(3,1073),(0,1074)]
private def c2110g1 := absTableU 2 3375 c2110g1Quotes
private theorem c2110g1OK : p67.wheel.CapTable c2110g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3375 c2110g1Quotes (by decide +kernel)
private def c2110g2Quotes : List (ℕ×ℕ) := [(3,1075),(4,1077),(1,1079),(6,1080),(3,1081),(6,1082),(0,1083),(2,1084),(5,1085),(5,1086),(4,1087),(2,1088),(0,1089),(2,1090),(1,1091),(0,1092)]
private def c2110g2 := absTableU 2 3436 c2110g2Quotes
private theorem c2110g2OK : p67.wheel.CapTable c2110g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3436 c2110g2Quotes (by decide +kernel)
private def c2110g3Quotes : List (ℕ×ℕ) := [(1,1093),(3,1094),(1,1095),(14,1096),(1,1097),(4,1098),(2,1100),(4,1102),(1,1104),(10,1105),(1,1108),(2,1109),(14,1110),(9,1113),(7,1116),(0,1117)]
private def c2110g3 := absTableU 2 3505 c2110g3Quotes
private theorem c2110g3OK : p67.wheel.CapTable c2110g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3505 c2110g3Quotes (by decide +kernel)
private def c2110g4Quotes : List (ℕ×ℕ) := [(7,1118),(9,1121),(1,1125),(0,1126),(22,1127),(5,1133),(2,1135),(8,1136),(0,1138)]
private def c2110g4 := absTableU 2 3597 c2110g4Quotes
private theorem c2110g4OK : p67.wheel.CapTable c2110g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3597 c2110g4Quotes (by decide +kernel)
def box2110 := ((c2110g0 ++ c2110g1) ++ (c2110g2 ++ (c2110g3 ++ c2110g4)))
theorem paid2110 : PrimeHeightJob row job step2110 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2110g0OK c2110g1OK) (PhysicalCap.append c2110g2OK (PhysicalCap.append c2110g3OK c2110g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2110 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2110
end ClosedCusp.SmallWheel217
