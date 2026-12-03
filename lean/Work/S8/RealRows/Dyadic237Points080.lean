import S8.RealRows.Dyadic237Plan
import S8.RealRows.Bank293Row237Block0
import S8.RealRows.Bank293Row237Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row237Block2
import CapsGroup109
import CapsGroup113
import CapsGroup97
import Caps73u10
import S8.RealRows.CommonWheel237All
import Caps73u4
import Caps67u4
import CapsGroup127
import Caps67u1
import S8.RealRows.Bank293Row237Block3
import S8.RealRows.Dyadic237Wheel160
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s80_0 := job80.block.steps[0]'(by decide +kernel)
theorem s80_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_0 := ClosedCusp.Dyadic237.Wheel.B80S0.paid

def s80_1 := job80.block.steps[1]'(by decide +kernel)
theorem s80_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_1 := ClosedCusp.Dyadic237.Wheel.B80S1.paid

def s80_2 := job80.block.steps[2]'(by decide +kernel)
theorem s80_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_2 := ClosedCusp.Dyadic237.Wheel.B80S2.paid

def s80_3 := job80.block.steps[3]'(by decide +kernel)
theorem s80_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_3 := ClosedCusp.Dyadic237.Wheel.B80S3.paid

def s80_4 := job80.block.steps[4]'(by decide +kernel)
theorem s80_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_4 := ClosedCusp.Dyadic237.Wheel.B80S4.paid

def s80_5 := job80.block.steps[5]'(by decide +kernel)
theorem s80_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_5 := ClosedCusp.Dyadic237.Wheel.B80S5.paid

theorem paid80 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job80.block.steps, PrimeHeightJob r job80 s := by
  intro s hs
  change s∈[s80_0,s80_1,s80_2,s80_3,s80_4,s80_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s80_0_paid pe
  · exact s80_1_paid pe
  · exact s80_2_paid pe
  · exact s80_3_paid pe
  · exact s80_4_paid pe
  · exact s80_5_paid pe
#print axioms paid80
def s81_0 := job81.block.steps[0]'(by decide +kernel)
theorem s81_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_0 := ClosedCusp.Dyadic237.Wheel.B81S0.paid

def s81_1 := job81.block.steps[1]'(by decide +kernel)
def caps81_1 : List (ℕ×ℕ) := [(11032,1671),(11120,1688),(11232,1702),(11340,1716),(11452,1733),(11584,1752),(11632,1758),(11708,1768),(11728,1772),(11768,1780),(11888,1790),(12020,1808),(12184,1828),(12336,1853),(12492,1876),(12560,1885)]
theorem s81_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_1 := ClosedCusp.Dyadic237.Wheel.B81S1.paid

def s81_2 := job81.block.steps[2]'(by decide +kernel)
def caps81_2 : List (ℕ×ℕ) := [(10768,1636),(10892,1654),(11044,1673),(11188,1696),(11356,1718),(11360,1719),(11456,1734),(11536,1744),(11576,1749),(11704,1767),(11824,1786),(11996,1805),(12196,1831),(12252,1839)]
theorem s81_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_2 := ClosedCusp.Dyadic237.Wheel.B81S2.paid

def s81_3 := job81.block.steps[3]'(by decide +kernel)
def caps81_3 : List (ℕ×ℕ) := [(10220,1559),(10352,1575),(10476,1595),(10628,1614),(10776,1638),(10852,1650),(10932,1660),(10960,1662),(11072,1679),(11104,1685),(11188,1696),(11288,1710),(11304,1713),(11424,1728),(11580,1750),(11728,1772),(11928,1796)]
theorem s81_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_3 := ClosedCusp.Dyadic237.Wheel.B81S3.paid

def s81_4 := job81.block.steps[4]'(by decide +kernel)
def caps81_4 : List (ℕ×ℕ) := [(10012,1532),(10104,1545),(10228,1560),(10372,1579),(10548,1602),(10596,1610),(10712,1626),(10828,1644),(10932,1660),(11064,1677),(11200,1698),(11324,1715)]
theorem s81_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_4 := ClosedCusp.Dyadic237.Wheel.B81S4.paid

theorem paid81 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job81.block.steps, PrimeHeightJob r job81 s := by
  intro s hs
  change s∈[s81_0,s81_1,s81_2,s81_3,s81_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s81_0_paid pe
  · exact s81_1_paid pe
  · exact s81_2_paid pe
  · exact s81_3_paid pe
  · exact s81_4_paid pe
#print axioms paid81
def s82_0 := job82.block.steps[0]'(by decide +kernel)
theorem s82_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_0 := ClosedCusp.Dyadic237.Wheel.B82S0.paid

def s82_1 := job82.block.steps[1]'(by decide +kernel)
def caps82_1 : List (ℕ×ℕ) := [(9436,1451),(9524,1462),(9636,1476),(9756,1492),(9900,1511),(9968,1524),(10020,1534),(10052,1535),(10120,1548),(10168,1553),(10216,1558),(10340,1573),(10456,1592),(10596,1610),(10740,1632)]
theorem s82_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_1 := ClosedCusp.Dyadic237.Wheel.B82S1.paid

def s82_2 := job82.block.steps[2]'(by decide +kernel)
theorem s82_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_2 := ClosedCusp.Dyadic237.Wheel.B82S2.paid

def s82_3 := job82.block.steps[3]'(by decide +kernel)
def caps82_3 : List (ℕ×ℕ) := [(8744,1350),(8824,1362),(8904,1374),(8964,1384),(9036,1396),(9124,1407),(9204,1417),(9240,1421),(9248,1424),(9288,1430),(9332,1437),(9336,1438),(9384,1444),(9436,1451),(9456,1454),(9508,1460),(9588,1470),(9664,1479),(9700,1483),(9812,1501),(9948,1518),(10068,1539),(10204,1558)]
theorem s82_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_3 := ClosedCusp.Dyadic237.Wheel.B82S3.paid

def s82_4 := job82.block.steps[4]'(by decide +kernel)
def caps82_4 : List (ℕ×ℕ) := [(8476,1312),(8572,1326),(8692,1342),(8820,1360),(8932,1379),(8944,1380),(8988,1390),(9060,1397),(9128,1408),(9168,1415),(9196,1416),(9288,1430),(9404,1445),(9528,1463),(9688,1481)]
theorem s82_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_4 := ClosedCusp.Dyadic237.Wheel.B82S4.paid

theorem paid82 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job82.block.steps, PrimeHeightJob r job82 s := by
  intro s hs
  change s∈[s82_0,s82_1,s82_2,s82_3,s82_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s82_0_paid pe
  · exact s82_1_paid pe
  · exact s82_2_paid pe
  · exact s82_3_paid pe
  · exact s82_4_paid pe
#print axioms paid82
def s83_0 := job83.block.steps[0]'(by decide +kernel)
def caps83_0 : List (ℕ×ℕ) := [(8300,1289),(8368,1298),(8452,1310),(8540,1323),(8664,1337),(8760,1353),(8828,1363),(8864,1369),(8896,1372),(8964,1384),(9032,1395),(9100,1405),(9196,1416),(9288,1430),(9372,1443)]
theorem s83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_0 := ClosedCusp.Dyadic237.Wheel.B83S0.paid

def s83_1 := job83.block.steps[1]'(by decide +kernel)
def caps83_1 : List (ℕ×ℕ) := [(8100,1261),(8184,1272),(8260,1285),(8344,1297),(8448,1309),(8536,1322),(8592,1327),(8620,1332),(8700,1343),(8712,1345),(8820,1360),(8912,1376),(8992,1391),(9088,1403),(9192,1416)]
theorem s83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_1 := ClosedCusp.Dyadic237.Wheel.B83S1.paid

def s83_2 := job83.block.steps[2]'(by decide +kernel)
theorem s83_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_2 := ClosedCusp.Dyadic237.Wheel.B83S2.paid

def s83_3 := job83.block.steps[3]'(by decide +kernel)
def caps83_3 : List (ℕ×ℕ) := [(7504,1175),(7596,1185),(7700,1201),(7804,1217),(7920,1232),(7992,1244),(8040,1251),(8072,1256),(8144,1268),(8176,1271),(8232,1280),(8268,1286),(8324,1292),(8444,1308),(8592,1327),(8724,1347)]
theorem s83_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_3 := ClosedCusp.Dyadic237.Wheel.B83S3.paid

def s83_4 := job83.block.steps[4]'(by decide +kernel)
def caps83_4 : List (ℕ×ℕ) := [(7132,1124),(7188,1131),(7240,1140),(7300,1148),(7348,1157),(7412,1164),(7504,1175),(7528,1179),(7600,1186),(7620,1189),(7668,1197),(7728,1207),(7828,1218),(7856,1223),(7920,1232),(7996,1245),(8080,1259),(8188,1273),(8288,1288)]
theorem s83_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_4 := ClosedCusp.Dyadic237.Wheel.B83S4.paid

theorem paid83 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job83.block.steps, PrimeHeightJob r job83 s := by
  intro s hs
  change s∈[s83_0,s83_1,s83_2,s83_3,s83_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s83_0_paid pe
  · exact s83_1_paid pe
  · exact s83_2_paid pe
  · exact s83_3_paid pe
  · exact s83_4_paid pe
#print axioms paid83
end
end ClosedCusp.Dyadic237.Exec
