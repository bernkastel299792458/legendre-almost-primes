import S8.RealRows.Dyadic247Plan
import S8.RealRows.Bank293Row247Block0
import S8.RealRows.Bank293Row247Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row247Block2
import CapsGroup127
import CapsGroup109
import CapsGroup113
import Caps73u10
import Caps67u10
import S8.RealRows.CommonWheel247All
import Caps73u4
import Caps67u4
import CapsGroup97
import Caps67u1
import S8.RealRows.Dyadic247Wheel160
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s82_0 := job82.block.steps[0]'(by decide +kernel)
theorem s82_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_0 := ClosedCusp.Dyadic247.Wheel.B82S0.paid

def s82_1 := job82.block.steps[1]'(by decide +kernel)
def caps82_1 : List (ℕ×ℕ) := [(13684,2038),(13872,2064),(14076,2092),(14312,2123),(14460,2146),(14536,2158),(14596,2168),(14704,2181),(14772,2188),(14936,2215),(15104,2238),(15320,2264),(15552,2293)]
theorem s82_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_1 := ClosedCusp.Dyadic247.Wheel.B82S1.paid

def s82_2 := job82.block.steps[2]'(by decide +kernel)
theorem s82_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_2 := ClosedCusp.Dyadic247.Wheel.B82S2.paid

def s82_3 := job82.block.steps[3]'(by decide +kernel)
theorem s82_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_3 := ClosedCusp.Dyadic247.Wheel.B82S3.paid

def s82_4 := job82.block.steps[4]'(by decide +kernel)
theorem s82_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_4 := ClosedCusp.Dyadic247.Wheel.B82S4.paid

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
theorem s83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_0 := ClosedCusp.Dyadic247.Wheel.B83S0.paid

def s83_1 := job83.block.steps[1]'(by decide +kernel)
theorem s83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_1 := ClosedCusp.Dyadic247.Wheel.B83S1.paid

def s83_2 := job83.block.steps[2]'(by decide +kernel)
theorem s83_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_2 := ClosedCusp.Dyadic247.Wheel.B83S2.paid

def s83_3 := job83.block.steps[3]'(by decide +kernel)
def caps83_3 : List (ℕ×ℕ) := [(10748,1633),(10852,1650),(10980,1666),(11104,1685),(11240,1703),(11308,1714),(11400,1725),(11508,1740),(11580,1750),(11616,1756),(11728,1772),(11760,1777),(11888,1790),(12064,1814),(12264,1841),(12472,1872),(12516,1880)]
theorem s83_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_3 := ClosedCusp.Dyadic247.Wheel.B83S3.paid

def s83_4 := job83.block.steps[4]'(by decide +kernel)
def caps83_4 : List (ℕ×ℕ) := [(10236,1562),(10356,1576),(10480,1596),(10632,1615),(10768,1636),(10844,1648),(10928,1659),(10932,1660),(11044,1673),(11100,1684),(11136,1690),(11244,1704),(11256,1705),(11380,1723),(11524,1742),(11688,1764),(11860,1789)]
theorem s83_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_4 := ClosedCusp.Dyadic247.Wheel.B83S4.paid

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
def s84_0 := job84.block.steps[0]'(by decide +kernel)
def caps84_0 : List (ℕ×ℕ) := [(10176,1554),(10296,1568),(10424,1586),(10576,1606),(10696,1624),(10724,1630),(10820,1642),(10904,1657),(11008,1670),(11112,1686),(11232,1702),(11288,1710)]
theorem s84_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_0 := ClosedCusp.Dyadic247.Wheel.B84S0.paid

def s84_1 := job84.block.steps[1]'(by decide +kernel)
def caps84_1 : List (ℕ×ℕ) := [(9932,1515),(10016,1533),(10108,1546),(10228,1560),(10372,1579),(10444,1590),(10532,1601),(10548,1602),(10672,1619),(10776,1638),(10888,1653),(11032,1671),(11160,1693),(11232,1702)]
theorem s84_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_1 := ClosedCusp.Dyadic247.Wheel.B84S1.paid

def s84_2 := job84.block.steps[2]'(by decide +kernel)
theorem s84_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_2 := ClosedCusp.Dyadic247.Wheel.B84S2.paid

def s84_3 := job84.block.steps[3]'(by decide +kernel)
theorem s84_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_3 := ClosedCusp.Dyadic247.Wheel.B84S3.paid

def s84_4 := job84.block.steps[4]'(by decide +kernel)
def caps84_4 : List (ℕ×ℕ) := [(8692,1342),(8800,1358),(8908,1375),(9000,1392),(9120,1406),(9196,1416),(9256,1425),(9272,1428),(9352,1440),(9408,1446),(9436,1451),(9528,1463),(9560,1467),(9660,1479),(9808,1500),(9960,1521),(10080,1540)]
theorem s84_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_4 := ClosedCusp.Dyadic247.Wheel.B84S4.paid

def s84_5 := job84.block.steps[5]'(by decide +kernel)
def caps84_5 : List (ℕ×ℕ) := [(8616,1331),(8724,1347),(8832,1364),(8952,1382),(9032,1395),(9060,1397),(9092,1404),(9160,1413),(9248,1424),(9336,1438),(9436,1451),(9548,1465)]
theorem s84_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_5 := ClosedCusp.Dyadic247.Wheel.B84S5.paid

theorem paid84 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job84.block.steps, PrimeHeightJob r job84 s := by
  intro s hs
  change s∈[s84_0,s84_1,s84_2,s84_3,s84_4,s84_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s84_0_paid pe
  · exact s84_1_paid pe
  · exact s84_2_paid pe
  · exact s84_3_paid pe
  · exact s84_4_paid pe
  · exact s84_5_paid pe
#print axioms paid84
def s85_0 := job85.block.steps[0]'(by decide +kernel)
def caps85_0 : List (ℕ×ℕ) := [(8448,1309),(8536,1322),(8656,1336),(8764,1355),(8896,1372),(8964,1384),(8976,1387),(9032,1395),(9100,1405),(9196,1416),(9288,1430),(9404,1445),(9456,1454)]
theorem s85_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_0 := ClosedCusp.Dyadic247.Wheel.B85S0.paid

def s85_1 := job85.block.steps[1]'(by decide +kernel)
def caps85_1 : List (ℕ×ℕ) := [(8220,1278),(8304,1290),(8400,1302),(8512,1318),(8656,1336),(8672,1339),(8760,1353),(8804,1359),(8820,1360),(8856,1367),(8952,1382),(9060,1397),(9160,1413),(9280,1429),(9300,1432)]
theorem s85_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_1 := ClosedCusp.Dyadic247.Wheel.B85S1.paid

def s85_2 := job85.block.steps[2]'(by decide +kernel)
def caps85_2 : List (ℕ×ℕ) := [(7800,1215),(7888,1228),(7972,1241),(8064,1255),(8152,1269),(8188,1273),(8240,1282),(8256,1284),(8304,1290),(8384,1300),(8476,1312),(8528,1320),(8592,1327),(8712,1345),(8832,1364),(8960,1383),(9060,1397)]
theorem s85_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_2 := ClosedCusp.Dyadic247.Wheel.B85S2.paid

def s85_3 := job85.block.steps[3]'(by decide +kernel)
def caps85_3 : List (ℕ×ℕ) := [(7348,1157),(7392,1161),(7464,1168),(7528,1179),(7620,1189),(7712,1204),(7776,1211),(7832,1219),(7844,1222),(7920,1232),(7948,1237),(7992,1244),(8072,1256),(8140,1267),(8144,1268),(8232,1280),(8328,1293),(8444,1308),(8572,1326)]
theorem s85_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_3 := ClosedCusp.Dyadic247.Wheel.B85S3.paid

def s85_4 := job85.block.steps[4]'(by decide +kernel)
def caps85_4 : List (ℕ×ℕ) := [(7188,1131),(7220,1137),(7260,1142),(7308,1149),(7340,1156),(7392,1161),(7480,1170),(7580,1183),(7588,1184),(7636,1192),(7700,1201),(7720,1206),(7776,1211),(7856,1223),(7940,1235),(8020,1247),(8100,1261),(8116,1263)]
theorem s85_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_4 := ClosedCusp.Dyadic247.Wheel.B85S4.paid

theorem paid85 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job85.block.steps, PrimeHeightJob r job85 s := by
  intro s hs
  change s∈[s85_0,s85_1,s85_2,s85_3,s85_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s85_0_paid pe
  · exact s85_1_paid pe
  · exact s85_2_paid pe
  · exact s85_3_paid pe
  · exact s85_4_paid pe
#print axioms paid85
end
end ClosedCusp.Dyadic247.Exec
