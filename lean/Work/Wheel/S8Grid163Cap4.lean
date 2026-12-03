import Wheel.Shelves.U4To193
import Wheel.ShortSound
import Wheel.S8Grid163Data
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
open QuotientTable
private def fine4Part0Quotes : List (ℕ×ℕ) := [(9,1026),(9,1033),(6,1039),(11,1045),(0,1050),(6,1051),(4,1055),(0,1058),(10,1059),(2,1063),(7,1066),(6,1070),(0,1075),(1,1076),(5,1077),(7,1079),(6,1084),(5,1089),(1,1092),(2,1093),(6,1096),(1,1099),(2,1101),(2,1103),(3,1105),(2,1107),(1,1109),(2,1110),(4,1111),(1,1114),(0,1116),(3,1117),(2,1119),(3,1122),(3,1124),(0,1126)]
private def fine4Part0Table := absTableU 4 1620 fine4Part0Quotes
private theorem fine4Part0Sound : primes.wheel.CapTable fine4Part0Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 1620 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine4Part36Quotes : List (ℕ×ℕ) := [(3,1127),(5,1129),(1,1132),(1,1133),(5,1136),(0,1138),(0,1139),(4,1140),(5,1142),(0,1146),(5,1147),(1,1150),(2,1151),(1,1154),(4,1156),(7,1159),(16,1161),(6,1167),(2,1171),(3,1173),(20,1177),(0,1186),(7,1187),(8,1192),(6,1198),(2,1201),(16,1204),(4,1213),(10,1215),(2,1222),(15,1223),(5,1232),(10,1236),(12,1243),(8,1251),(0,1257)]
private def fine4Part36Table := absTableU 4 1788 fine4Part36Quotes
private theorem fine4Part36Sound : primes.wheel.CapTable fine4Part36Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 1788 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine4Part72Quotes : List (ℕ×ℕ) := [(2,1262),(1,1263),(6,1265),(4,1269),(5,1270),(9,1275),(0,1281),(3,1282),(3,1284),(3,1287),(2,1288),(0,1289),(3,1290),(3,1291),(8,1295),(2,1298),(7,1300),(7,1307),(0,1309),(5,1310),(0,1312),(1,1313),(5,1314),(4,1318),(0,1321),(0,1322),(14,1323),(3,1328),(5,1331),(5,1335),(1,1337),(3,1339),(3,1341),(1,1344),(2,1345),(0,1347)]
private def fine4Part72Table := absTableU 4 2026 fine4Part72Quotes
private theorem fine4Part72Sound : primes.wheel.CapTable fine4Part72Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 2026 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine4Part108Quotes : List (ℕ×ℕ) := [(0,1350),(3,1351),(6,1355),(0,1356),(0,1357),(7,1358),(5,1364),(0,1367),(0,1368),(7,1369),(1,1372),(2,1374),(6,1377),(0,1380),(3,1381),(2,1384),(1,1387),(3,1389),(0,1392),(6,1394),(9,1395),(2,1400),(8,1402),(4,1406),(4,1410),(1,1413),(13,1415),(3,1420),(11,1421),(9,1430),(5,1436),(12,1440),(3,1445),(2,1448),(22,1450),(0,1462)]
private def fine4Part108Table := absTableU 4 2186 fine4Part108Quotes
private theorem fine4Part108Sound : primes.wheel.CapTable fine4Part108Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 2186 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine4Part144Quotes : List (ℕ×ℕ) := [(6,1466),(2,1469),(10,1471),(17,1476),(14,1485),(9,1494),(19,1500),(7,1509),(10,1514),(13,1523),(8,1534),(1,1536),(9,1538),(11,1545),(5,1551),(9,1554),(2,1558),(4,1560),(8,1563),(2,1567),(0,1568),(13,1569),(5,1576),(9,1581),(1,1585),(7,1587),(3,1593),(17,1595),(6,1602),(2,1606),(9,1609),(0,1614),(11,1615),(3,1621),(3,1624),(0,1626)]
private def fine4Part144Table := absTableU 4 2388 fine4Part144Quotes
private theorem fine4Part144Sound : primes.wheel.CapTable fine4Part144Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 2388 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine4Part180Quotes : List (ℕ×ℕ) := [(1,1627),(10,1630),(7,1636),(4,1640),(0,1642),(4,1643),(8,1648),(0,1652),(0,1652),(1,1653),(3,1655),(4,1658),(0,1660),(6,1661),(3,1663),(3,1666),(0,1668),(10,1669),(5,1673),(0,1678),(0,1679),(1,1680),(4,1681),(6,1685),(6,1689),(5,1693),(3,1695),(0,1698),(0,1699),(8,1700),(10,1704),(2,1710),(10,1712),(6,1717),(0,1721),(0,1722)]
private def fine4Part180Table := absTableU 4 2679 fine4Part180Quotes
private theorem fine4Part180Sound : primes.wheel.CapTable fine4Part180Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 2679 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine4Part216Quotes : List (ℕ×ℕ) := [(2,1726),(9,1728),(17,1736),(4,1744),(2,1746),(1,1748),(7,1749),(22,1755),(5,1766),(2,1771),(7,1774),(12,1780),(16,1784),(7,1790),(7,1794),(6,1802),(9,1804),(24,1808),(15,1824),(0,1828),(8,1829),(28,1835),(1,1854),(3,1855),(33,1859),(16,1877),(8,1887),(19,1890),(31,1902),(0,1918),(7,1919),(12,1924),(0,1929),(43,1930),(12,1955),(0,1963)]
private def fine4Part216Table := absTableU 4 2853 fine4Part216Quotes
private theorem fine4Part216Sound : primes.wheel.CapTable fine4Part216Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 2853 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine4Part252Quotes : List (ℕ×ℕ) := [(4,1974),(37,1977),(3,1996),(52,1998),(18,2026),(77,2036),(0,2079)]
private def fine4Part252Table := absTableU 4 3298 fine4Part252Quotes
private theorem fine4Part252Sound : primes.wheel.CapTable fine4Part252Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 3298 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
def caps4 := [fine4Part0Table,fine4Part36Table,fine4Part72Table,fine4Part108Table,fine4Part144Table,fine4Part180Table,fine4Part216Table,fine4Part252Table].flatten
theorem sound4 : primes.wheel.CapTable caps4 := by
  intro p hp
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fine4Part0Sound p hp
  · exact fine4Part36Sound p hp
  · exact fine4Part72Sound p hp
  · exact fine4Part108Sound p hp
  · exact fine4Part144Sound p hp
  · exact fine4Part180Sound p hp
  · exact fine4Part216Sound p hp
  · exact fine4Part252Sound p hp
#print axioms sound4
end ClosedCusp.S8Grid163
