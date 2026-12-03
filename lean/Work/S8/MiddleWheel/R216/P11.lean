import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2096 := priorityStep (32992713333333333333333377/37440000000000000000000000) (264136113333333333333333683/299520000000000000000000000) 1150096822156000000 216572000000 736280405000000
private def c2096g0Quotes : List (ℕ×ℕ) := [(8,1588),(17,1591),(3,1595),(12,1598),(1,1599),(4,1600),(5,1602),(4,1605),(7,1606),(6,1608),(9,1610),(0,1612),(3,1613),(6,1615),(0,1617),(0,1619)]
private def c2096g0 := absTableU 2 5271 c2096g0Quotes
private theorem c2096g0OK : p67.wheel.CapTable c2096g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5271 c2096g0Quotes (by decide +kernel)
private def c2096g1Quotes : List (ℕ×ℕ) := [(2,1620),(1,1621),(4,1622),(0,1623),(2,1624),(1,1625),(9,1626),(1,1628),(0,1629),(13,1630),(0,1633),(13,1634),(1,1636),(6,1637),(2,1638),(0,1639)]
private def c2096g1 := absTableU 2 5375 c2096g1Quotes
private theorem c2096g1OK : p67.wheel.CapTable c2096g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5375 c2096g1Quotes (by decide +kernel)
private def c2096g2Quotes : List (ℕ×ℕ) := [(4,1640),(4,1641),(5,1642),(1,1643),(1,1644),(1,1645),(7,1646),(6,1647),(0,1649),(0,1650),(12,1651),(1,1653),(2,1654),(0,1655),(11,1656),(0,1657)]
private def c2096g2 := absTableU 2 5448 c2096g2Quotes
private theorem c2096g2OK : p67.wheel.CapTable c2096g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5448 c2096g2Quotes (by decide +kernel)
private def c2096g3Quotes : List (ℕ×ℕ) := [(3,1660),(2,1662),(2,1663),(2,1665),(1,1666),(1,1667),(7,1668),(2,1670),(4,1671),(3,1672),(2,1673),(0,1675),(1,1676),(9,1677),(17,1678),(0,1680)]
private def c2096g3 := absTableU 2 5528 c2096g3Quotes
private theorem c2096g3OK : p67.wheel.CapTable c2096g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5528 c2096g3Quotes (by decide +kernel)
private def c2096g4Quotes : List (ℕ×ℕ) := [(1,1681),(9,1682),(0,1683),(1,1684),(3,1685),(11,1686),(4,1690),(0,1692),(9,1693),(16,1694),(4,1697),(0,1698),(1,1699),(4,1700),(6,1701),(0,1704)]
private def c2096g4 := absTableU 2 5601 c2096g4Quotes
private theorem c2096g4OK : p67.wheel.CapTable c2096g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5601 c2096g4Quotes (by decide +kernel)
private def c2096g5Quotes : List (ℕ×ℕ) := [(10,1705),(8,1708),(5,1713),(0,1715),(3,1716),(3,1718),(26,1719),(1,1722),(4,1723),(4,1725),(3,1727),(1,1728),(24,1729),(13,1736),(9,1738),(0,1740)]
private def c2096g5 := absTableU 2 5686 c2096g5Quotes
private theorem c2096g5OK : p67.wheel.CapTable c2096g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5686 c2096g5Quotes (by decide +kernel)
private def c2096g6Quotes : List (ℕ×ℕ) := [(19,1748),(1,1753),(15,1754),(0,1758)]
private def c2096g6 := absTableU 2 5835 c2096g6Quotes
private theorem c2096g6OK : p67.wheel.CapTable c2096g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5835 c2096g6Quotes (by decide +kernel)
def box2096 := ((c2096g0 ++ (c2096g1 ++ c2096g2)) ++ ((c2096g3 ++ c2096g4) ++ (c2096g5 ++ c2096g6)))
theorem paid2096 : PrimeHeightJob row job step2096 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2096g0OK (PhysicalCap.append c2096g1OK c2096g2OK)) (PhysicalCap.append (PhysicalCap.append c2096g3OK c2096g4OK) (PhysicalCap.append c2096g5OK c2096g6OK))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2096 rfl (by decide +kernel) (by decide +kernel)
def step2098 := priorityStep (264136113333333333333333683/299520000000000000000000000) (1762203466666666666666669/1996800000000000000000000) 1145087389083000000 216094000000 735738695000000
private def c2098g0Quotes : List (ℕ×ℕ) := [(11,1484),(5,1487),(2,1490),(17,1491),(2,1494),(2,1495),(2,1496),(2,1497),(5,1498),(0,1501),(6,1502),(11,1504),(1,1507),(1,1508),(2,1509),(0,1510)]
private def c2098g0 := absTableU 2 4893 c2098g0Quotes
private theorem c2098g0OK : p67.wheel.CapTable c2098g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4893 c2098g0Quotes (by decide +kernel)
private def c2098g1Quotes : List (ℕ×ℕ) := [(0,1511),(0,1512),(1,1513),(1,1514),(14,1515),(3,1516),(1,1517),(3,1518),(1,1520),(6,1521),(5,1522),(1,1523),(0,1524),(3,1525),(7,1526),(0,1527)]
private def c2098g1 := absTableU 2 4980 c2098g1Quotes
private theorem c2098g1OK : p67.wheel.CapTable c2098g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4980 c2098g1Quotes (by decide +kernel)
private def c2098g2Quotes : List (ℕ×ℕ) := [(8,1528),(1,1529),(2,1530),(2,1531),(2,1532),(2,1533),(3,1534),(4,1535),(0,1536),(4,1537),(2,1538),(2,1539),(0,1540),(2,1541),(2,1542),(0,1543)]
private def c2098g2 := absTableU 2 5044 c2098g2Quotes
private theorem c2098g2OK : p67.wheel.CapTable c2098g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5044 c2098g2Quotes (by decide +kernel)
private def c2098g3Quotes : List (ℕ×ℕ) := [(6,1544),(13,1545),(2,1546),(3,1547),(1,1548),(3,1549),(10,1550),(2,1551),(2,1552),(0,1553),(5,1554),(2,1556),(6,1557),(2,1558),(4,1559),(0,1560)]
private def c2098g3 := absTableU 2 5097 c2098g3Quotes
private theorem c2098g3OK : p67.wheel.CapTable c2098g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5097 c2098g3Quotes (by decide +kernel)
private def c2098g4Quotes : List (ℕ×ℕ) := [(4,1561),(5,1562),(0,1563),(2,1564),(2,1565),(1,1568),(5,1569),(2,1570),(4,1571),(2,1573),(1,1574),(1,1575),(5,1576),(4,1577),(2,1578),(0,1579)]
private def c2098g4 := absTableU 2 5176 c2098g4Quotes
private theorem c2098g4OK : p67.wheel.CapTable c2098g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5176 c2098g4Quotes (by decide +kernel)
private def c2098g5Quotes : List (ℕ×ℕ) := [(0,1580),(4,1581),(12,1583),(5,1584),(7,1586),(2,1587),(2,1588),(0,1589),(4,1590),(3,1591),(10,1593),(2,1594),(3,1595),(14,1598),(2,1600),(0,1601)]
private def c2098g5 := absTableU 2 5235 c2098g5Quotes
private theorem c2098g5OK : p67.wheel.CapTable c2098g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5235 c2098g5Quotes (by decide +kernel)
private def c2098g6Quotes : List (ℕ×ℕ) := [(3,1602),(1,1604),(12,1605),(4,1608),(11,1609),(4,1612),(6,1615),(0,1617),(6,1619),(6,1621),(15,1623),(1,1628),(14,1629),(6,1633),(19,1635),(0,1639)]
private def c2098g6 := absTableU 2 5322 c2098g6Quotes
private theorem c2098g6OK : p67.wheel.CapTable c2098g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5322 c2098g6Quotes (by decide +kernel)
private def c2098g7Quotes : List (ℕ×ℕ) := [(0,1642)]
private def c2098g7 := absTableU 2 5458 c2098g7Quotes
private theorem c2098g7OK : p67.wheel.CapTable c2098g7 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5458 c2098g7Quotes (by decide +kernel)
def box2098 := (((c2098g0 ++ c2098g1) ++ (c2098g2 ++ c2098g3)) ++ ((c2098g4 ++ c2098g5) ++ (c2098g6 ++ c2098g7)))
theorem paid2098 : PrimeHeightJob row job step2098 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2098g0OK c2098g1OK) (PhysicalCap.append c2098g2OK c2098g3OK)) (PhysicalCap.append (PhysicalCap.append c2098g4OK c2098g5OK) (PhysicalCap.append c2098g6OK c2098g7OK))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2098 rfl (by decide +kernel) (by decide +kernel)
def step2100 := priorityStep (1762203466666666666666669/1996800000000000000000000) (264524926666666666666667017/299520000000000000000000000) 1140784706882000000 215618000000 735197782000000
private def c2100g0Quotes : List (ℕ×ℕ) := [(9,1388),(19,1391),(14,1394),(5,1397),(0,1399),(9,1400),(8,1403),(1,1405),(13,1406),(0,1407),(1,1408),(3,1409),(2,1410),(1,1411),(0,1412),(0,1413)]
private def c2100g0 := absTableU 2 4536 c2100g0Quotes
private theorem c2100g0OK : p67.wheel.CapTable c2100g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4536 c2100g0Quotes (by decide +kernel)
private def c2100g1Quotes : List (ℕ×ℕ) := [(2,1415),(8,1416),(0,1417),(1,1418),(1,1419),(0,1421),(1,1422),(4,1423),(6,1425),(5,1426),(1,1427),(1,1428),(2,1429),(12,1430),(1,1432),(0,1433)]
private def c2100g1 := absTableU 2 4645 c2100g1Quotes
private theorem c2100g1OK : p67.wheel.CapTable c2100g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4645 c2100g1Quotes (by decide +kernel)
private def c2100g2Quotes : List (ℕ×ℕ) := [(3,1434),(1,1435),(0,1436),(6,1437),(3,1438),(0,1439),(1,1440),(4,1441),(7,1442),(1,1443),(5,1444),(2,1445),(3,1446),(1,1447),(5,1448),(0,1449)]
private def c2100g2 := absTableU 2 4707 c2100g2Quotes
private theorem c2100g2OK : p67.wheel.CapTable c2100g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4707 c2100g2Quotes (by decide +kernel)
private def c2100g3Quotes : List (ℕ×ℕ) := [(6,1450),(1,1452),(6,1453),(6,1454),(4,1455),(4,1456),(1,1457),(5,1458),(3,1459),(5,1460),(2,1463),(11,1464),(4,1465),(1,1466),(5,1467),(0,1470)]
private def c2100g3 := absTableU 2 4767 c2100g3Quotes
private theorem c2100g3OK : p67.wheel.CapTable c2100g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4767 c2100g3Quotes (by decide +kernel)
private def c2100g4Quotes : List (ℕ×ℕ) := [(3,1472),(2,1474),(1,1475),(2,1476),(0,1477),(1,1478),(2,1479),(3,1480),(16,1482),(2,1483),(4,1484),(1,1485),(4,1486),(2,1487),(9,1489),(0,1492)]
private def c2100g4 := absTableU 2 4851 c2100g4Quotes
private theorem c2100g4OK : p67.wheel.CapTable c2100g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4851 c2100g4Quotes (by decide +kernel)
private def c2100g5Quotes : List (ℕ×ℕ) := [(2,1495),(2,1496),(2,1497),(5,1498),(6,1501),(12,1504),(1,1507),(4,1508),(2,1510),(1,1511),(22,1513),(1,1517),(3,1518),(1,1520),(6,1521),(0,1522)]
private def c2100g5 := absTableU 2 4935 c2100g5Quotes
private theorem c2100g5OK : p67.wheel.CapTable c2100g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4935 c2100g5Quotes (by decide +kernel)
private def c2100g6Quotes : List (ℕ×ℕ) := [(22,1523),(8,1528),(5,1529),(12,1532),(0,1536)]
private def c2100g6 := absTableU 2 5021 c2100g6Quotes
private theorem c2100g6OK : p67.wheel.CapTable c2100g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5021 c2100g6Quotes (by decide +kernel)
def box2100 := ((c2100g0 ++ (c2100g1 ++ c2100g2)) ++ ((c2100g3 ++ c2100g4) ++ (c2100g5 ++ c2100g6)))
theorem paid2100 : PrimeHeightJob row job step2100 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2100g0OK (PhysicalCap.append c2100g1OK c2100g2OK)) (PhysicalCap.append (PhysicalCap.append c2100g3OK c2100g4OK) (PhysicalCap.append c2100g5OK c2100g6OK))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2100 rfl (by decide +kernel) (by decide +kernel)
def step2102 := priorityStep (264524926666666666666667017/299520000000000000000000000) (66179833333333333333333421/74880000000000000000000000) 1135945877372000000 215143000000 734657663000000
private def c2102g0Quotes : List (ℕ×ℕ) := [(14,1297),(2,1302),(6,1303),(0,1306),(16,1307),(5,1309),(18,1312),(4,1314),(9,1315),(6,1318),(1,1322),(4,1323),(5,1324),(3,1325),(12,1326),(0,1329)]
private def c2102g0 := absTableU 2 4223 c2102g0Quotes
private theorem c2102g0OK : p67.wheel.CapTable c2102g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4223 c2102g0Quotes (by decide +kernel)
private def c2102g1Quotes : List (ℕ×ℕ) := [(1,1331),(9,1332),(2,1336),(4,1337),(1,1338),(3,1339),(3,1341),(10,1342),(2,1344),(0,1345),(1,1346),(7,1347),(4,1349),(2,1350),(1,1352),(0,1353)]
private def c2102g1 := absTableU 2 4351 c2102g1Quotes
private theorem c2102g1OK : p67.wheel.CapTable c2102g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4351 c2102g1Quotes (by decide +kernel)
private def c2102g2Quotes : List (ℕ×ℕ) := [(0,1355),(1,1356),(3,1357),(1,1358),(6,1359),(5,1360),(7,1362),(0,1364),(5,1365),(4,1366),(6,1368),(2,1369),(1,1370),(0,1371),(6,1372),(0,1373)]
private def c2102g2 := absTableU 2 4428 c2102g2Quotes
private theorem c2102g2OK : p67.wheel.CapTable c2102g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4428 c2102g2Quotes (by decide +kernel)
private def c2102g3Quotes : List (ℕ×ℕ) := [(6,1374),(0,1375),(6,1376),(7,1378),(1,1380),(2,1381),(3,1382),(5,1383),(4,1386),(5,1388),(2,1389),(18,1390),(1,1393),(4,1394),(6,1395),(0,1396)]
private def c2102g3 := absTableU 2 4493 c2102g3Quotes
private theorem c2102g3OK : p67.wheel.CapTable c2102g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4493 c2102g3Quotes (by decide +kernel)
private def c2102g4Quotes : List (ℕ×ℕ) := [(5,1399),(6,1401),(6,1404),(11,1405),(10,1407),(2,1410),(9,1411),(11,1415),(6,1417),(7,1421),(25,1425),(5,1431),(11,1432),(0,1437)]
private def c2102g4 := absTableU 2 4587 c2102g4Quotes
private theorem c2102g4OK : p67.wheel.CapTable c2102g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4587 c2102g4Quotes (by decide +kernel)
def box2102 := ((c2102g0 ++ c2102g1) ++ (c2102g2 ++ (c2102g3 ++ c2102g4)))
theorem paid2102 : PrimeHeightJob row job step2102 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2102g0OK c2102g1OK) (PhysicalCap.append c2102g2OK (PhysicalCap.append c2102g3OK c2102g4OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2102 rfl (by decide +kernel) (by decide +kernel)
def step2104 := priorityStep (66179833333333333333333421/74880000000000000000000000) (2264220000000000000000003/2560000000000000000000000) 1133334569129000000 214669000000 734118337000000
private def c2104g0Quotes : List (ℕ×ℕ) := [(14,1215),(13,1218),(17,1222),(14,1226),(10,1231),(5,1235),(6,1237),(3,1239),(1,1241),(5,1242),(0,1243),(5,1244),(1,1247),(8,1248),(2,1250),(0,1251)]
private def c2104g0 := absTableU 2 3934 c2104g0Quotes
private theorem c2104g0OK : p67.wheel.CapTable c2104g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3934 c2104g0Quotes (by decide +kernel)
private def c2104g1Quotes : List (ℕ×ℕ) := [(4,1252),(7,1253),(4,1255),(2,1256),(3,1257),(2,1258),(12,1259),(1,1260),(6,1261),(4,1264),(2,1265),(2,1267),(2,1268),(0,1269),(5,1270),(0,1271)]
private def c2104g1 := absTableU 2 4055 c2104g1Quotes
private theorem c2104g1OK : p67.wheel.CapTable c2104g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4055 c2104g1Quotes (by decide +kernel)
private def c2104g2Quotes : List (ℕ×ℕ) := [(5,1272),(2,1273),(5,1275),(7,1276),(20,1277),(1,1282),(2,1283),(1,1284),(10,1285),(9,1287),(13,1290),(0,1293),(3,1294),(6,1295),(8,1299),(0,1301)]
private def c2104g2 := absTableU 2 4129 c2104g2Quotes
private theorem c2104g2OK : p67.wheel.CapTable c2104g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4129 c2104g2Quotes (by decide +kernel)
private def c2104g3Quotes : List (ℕ×ℕ) := [(0,1304),(2,1305),(16,1307),(1,1309),(18,1310),(3,1313),(2,1314),(10,1315),(9,1317),(14,1323),(5,1326),(0,1328),(37,1329),(5,1340),(0,1342)]
private def c2104g3 := absTableU 2 4245 c2104g3Quotes
private theorem c2104g3OK : p67.wheel.CapTable c2104g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 4245 c2104g3Quotes (by decide +kernel)
def box2104 := ((c2104g0 ++ c2104g1) ++ (c2104g2 ++ c2104g3))
theorem paid2104 : PrimeHeightJob row job step2104 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2104g0OK c2104g1OK) (PhysicalCap.append c2104g2OK c2104g3OK)) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2104 rfl (by decide +kernel) (by decide +kernel)
def step2106 := priorityStep (2264220000000000000000003/2560000000000000000000000) (132554073333333333333333509/149760000000000000000000000) 1126399844564000000 214197000000 733579803000000
private def c2106g0Quotes : List (ℕ×ℕ) := [(9,1134),(5,1137),(6,1139),(2,1140),(6,1141),(18,1144),(2,1146),(8,1147),(4,1148),(3,1152),(4,1154),(6,1155),(4,1157),(2,1159),(6,1160),(0,1161)]
private def c2106g0 := absTableU 2 3645 c2106g0Quotes
private theorem c2106g0OK : p67.wheel.CapTable c2106g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3645 c2106g0Quotes (by decide +kernel)
private def c2106g1Quotes : List (ℕ×ℕ) := [(2,1162),(0,1163),(1,1164),(2,1165),(2,1166),(6,1167),(16,1168),(0,1169),(1,1170),(3,1171),(10,1173),(1,1176),(1,1177),(5,1178),(3,1180),(0,1181)]
private def c2106g1 := absTableU 2 3747 c2106g1Quotes
private theorem c2106g1OK : p67.wheel.CapTable c2106g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3747 c2106g1Quotes (by decide +kernel)
private def c2106g2Quotes : List (ℕ×ℕ) := [(1,1182),(11,1183),(2,1184),(3,1185),(1,1187),(11,1188),(0,1191),(4,1192),(5,1195),(0,1196),(2,1197),(4,1198),(12,1199),(1,1200),(0,1201),(0,1202)]
private def c2106g2 := absTableU 2 3817 c2106g2Quotes
private theorem c2106g2OK : p67.wheel.CapTable c2106g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3817 c2106g2Quotes (by decide +kernel)
private def c2106g3Quotes : List (ℕ×ℕ) := [(9,1203),(1,1205),(2,1206),(5,1207),(3,1208),(1,1209),(3,1210),(7,1211),(3,1213),(5,1215),(8,1216),(11,1218),(1,1221),(8,1222),(5,1224),(0,1225)]
private def c2106g3 := absTableU 2 3891 c2106g3Quotes
private theorem c2106g3OK : p67.wheel.CapTable c2106g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3891 c2106g3Quotes (by decide +kernel)
private def c2106g4Quotes : List (ℕ×ℕ) := [(6,1228),(5,1229),(12,1234),(7,1237),(10,1240),(8,1243),(8,1248),(1,1250),(15,1251),(3,1255),(0,1256)]
private def c2106g4 := absTableU 2 3987 c2106g4Quotes
private theorem c2106g4OK : p67.wheel.CapTable c2106g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3987 c2106g4Quotes (by decide +kernel)
def box2106 := ((c2106g0 ++ c2106g1) ++ (c2106g2 ++ (c2106g3 ++ c2106g4)))
theorem paid2106 : PrimeHeightJob row job step2106 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2106g0OK c2106g1OK) (PhysicalCap.append c2106g2OK (PhysicalCap.append c2106g3OK c2106g4OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2106 rfl (by decide +kernel) (by decide +kernel)
def step2108 := priorityStep (132554073333333333333333509/149760000000000000000000000) (53060510666666666666666737/59904000000000000000000000) 1123353960332000000 213726000000 733042058000000
private def c2108g0Quotes : List (ℕ×ℕ) := [(10,1062),(10,1067),(4,1070),(5,1071),(3,1073),(4,1074),(1,1076),(4,1077),(1,1079),(6,1080),(3,1081),(6,1082),(0,1083),(2,1084),(5,1085),(0,1086)]
private def c2108g0 := absTableU 2 3396 c2108g0Quotes
private theorem c2108g0OK : p67.wheel.CapTable c2108g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3396 c2108g0Quotes (by decide +kernel)
private def c2108g1Quotes : List (ℕ×ℕ) := [(4,1087),(2,1088),(0,1089),(2,1090),(1,1091),(9,1092),(1,1093),(3,1094),(1,1095),(14,1096),(1,1097),(1,1098),(2,1099),(2,1100),(4,1102),(0,1104)]
private def c2108g1 := absTableU 2 3481 c2108g1Quotes
private theorem c2108g1OK : p67.wheel.CapTable c2108g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3481 c2108g1Quotes (by decide +kernel)
private def c2108g2Quotes : List (ℕ×ℕ) := [(4,1105),(4,1106),(0,1107),(1,1108),(2,1109),(11,1110),(2,1112),(1,1113),(7,1114),(7,1116),(6,1117),(1,1119),(1,1120),(1,1121),(7,1122),(0,1125)]
private def c2108g2 := absTableU 2 3545 c2108g2Quotes
private theorem c2108g2OK : p67.wheel.CapTable c2108g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3545 c2108g2Quotes (by decide +kernel)
private def c2108g3Quotes : List (ℕ×ℕ) := [(0,1126),(0,1127),(10,1128),(4,1130),(6,1132),(2,1133),(1,1134),(5,1135),(1,1136),(4,1137),(7,1138),(6,1140),(2,1142),(21,1144),(8,1147),(0,1148)]
private def c2108g3 := absTableU 2 3617 c2108g3Quotes
private theorem c2108g3OK : p67.wheel.CapTable c2108g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3617 c2108g3Quotes (by decide +kernel)
private def c2108g4Quotes : List (ℕ×ℕ) := [(1,1151),(23,1152),(6,1160),(4,1161),(33,1163),(0,1170)]
private def c2108g4 := absTableU 2 3712 c2108g4Quotes
private theorem c2108g4OK : p67.wheel.CapTable c2108g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3712 c2108g4Quotes (by decide +kernel)
def box2108 := ((c2108g0 ++ c2108g1) ++ (c2108g2 ++ (c2108g3 ++ c2108g4)))
theorem paid2108 : PrimeHeightJob row job step2108 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2108g0OK c2108g1OK) (PhysicalCap.append c2108g2OK (PhysicalCap.append c2108g3OK c2108g4OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2108 rfl (by decide +kernel) (by decide +kernel)
def step2110 := priorityStep (53060510666666666666666737/59904000000000000000000000) (2765593333333333333333337/3120000000000000000000000) 1116672314595000000 213256000000 732505101000000
private def c2110g0Quotes : List (ℕ×ℕ) := [(14,992),(1,996),(14,997),(2,999),(5,1001),(6,1003),(7,1006),(5,1007),(5,1008),(6,1009),(4,1011),(2,1013),(4,1015),(6,1016),(0,1018),(0,1020)]
private def c2110g0 := absTableU 2 3160 c2110g0Quotes
private theorem c2110g0OK : p67.wheel.CapTable c2110g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3160 c2110g0Quotes (by decide +kernel)
private def c2110g1Quotes : List (ℕ×ℕ) := [(1,1022),(8,1023),(0,1024),(2,1025),(3,1026),(1,1027),(1,1028),(2,1029),(3,1030),(1,1031),(11,1032),(0,1034),(5,1035),(1,1036),(5,1038),(0,1039)]
private def c2110g1 := absTableU 2 3259 c2110g1Quotes
private theorem c2110g1OK : p67.wheel.CapTable c2110g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3259 c2110g1Quotes (by decide +kernel)
private def c2110g2Quotes : List (ℕ×ℕ) := [(2,1040),(2,1041),(2,1043),(1,1044),(1,1045),(6,1046),(3,1047),(1,1048),(11,1049),(2,1050),(4,1052),(4,1053),(1,1055),(0,1056),(1,1057),(0,1058)]
private def c2110g2 := absTableU 2 3322 c2110g2Quotes
private theorem c2110g2OK : p67.wheel.CapTable c2110g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3322 c2110g2Quotes (by decide +kernel)
private def c2110g3Quotes : List (ℕ×ℕ) := [(0,1060),(4,1061),(2,1062),(2,1064),(2,1065),(5,1066),(4,1068),(1,1069),(4,1070),(5,1071),(3,1073),(2,1074),(1,1075),(1,1076),(13,1077),(0,1081)]
private def c2110g3 := absTableU 2 3390 c2110g3Quotes
private theorem c2110g3OK : p67.wheel.CapTable c2110g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3390 c2110g3Quotes (by decide +kernel)
private def c2110g4Quotes : List (ℕ×ℕ) := [(10,1082),(5,1085),(10,1086),(3,1088),(9,1090),(16,1093),(0,1097)]
private def c2110g4 := absTableU 2 3458 c2110g4Quotes
private theorem c2110g4OK : p67.wheel.CapTable c2110g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3458 c2110g4Quotes (by decide +kernel)
def box2110 := ((c2110g0 ++ c2110g1) ++ (c2110g2 ++ (c2110g3 ++ c2110g4)))
theorem paid2110 : PrimeHeightJob row job step2110 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2110g0OK c2110g1OK) (PhysicalCap.append c2110g2OK (PhysicalCap.append c2110g3OK c2110g4OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2110 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2110
end ClosedCusp.SmallWheel216
