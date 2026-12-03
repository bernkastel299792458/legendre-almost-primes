import S8.RealRows.Dyadic244Plan
import S8.RealRows.Bank293Row244Block0
import S8.RealRows.Bank293Row244Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row244Block2
import CapsGroup127
import CapsGroup113
import CapsGroup109
import Caps73u10
import Caps73u4
import S8.RealRows.CommonWheel244All
import Caps67u4
import CapsGroup97
import Caps67u1
import S8.RealRows.Dyadic244Wheel160
namespace ClosedCusp.Dyadic244.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s82_0 := job82.block.steps[0]'(by decide +kernel)
theorem s82_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_0 := ClosedCusp.Dyadic244.Wheel.B82S0.paid

def s82_1 := job82.block.steps[1]'(by decide +kernel)
theorem s82_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_1 := ClosedCusp.Dyadic244.Wheel.B82S1.paid

def s82_2 := job82.block.steps[2]'(by decide +kernel)
theorem s82_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_2 := ClosedCusp.Dyadic244.Wheel.B82S2.paid

def s82_3 := job82.block.steps[3]'(by decide +kernel)
theorem s82_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_3 := ClosedCusp.Dyadic244.Wheel.B82S3.paid

def s82_4 := job82.block.steps[4]'(by decide +kernel)
def caps82_4 : List (ℕ×ℕ) := [(10900,1656),(10996,1668),(11088,1682),(11188,1696),(11300,1712),(11424,1728),(11504,1739),(11568,1748),(11640,1759),(11720,1770),(11792,1782),(11844,1787),(11912,1793),(12052,1812),(12208,1833),(12356,1857),(12500,1877)]
theorem s82_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_4 := ClosedCusp.Dyadic244.Wheel.B82S4.paid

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
def caps83_0 : List (ℕ×ℕ) := [(10724,1630),(10836,1645),(10968,1664),(11100,1684),(11256,1705),(11300,1712),(11400,1725),(11424,1728),(11440,1732),(11508,1740),(11616,1756),(11732,1773),(11900,1791),(12076,1816)]
theorem s83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_0 := ClosedCusp.Dyadic244.Wheel.B83S0.paid

def s83_1 := job83.block.steps[1]'(by decide +kernel)
theorem s83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_1 := ClosedCusp.Dyadic244.Wheel.B83S1.paid

def s83_2 := job83.block.steps[2]'(by decide +kernel)
def caps83_2 : List (ℕ×ℕ) := [(10168,1553),(10276,1566),(10380,1581),(10480,1596),(10628,1614),(10720,1629),(10776,1638),(10852,1650),(10932,1660),(10960,1662),(11072,1679),(11188,1696),(11304,1713),(11424,1728),(11536,1744)]
theorem s83_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_2 := ClosedCusp.Dyadic244.Wheel.B83S2.paid

def s83_3 := job83.block.steps[3]'(by decide +kernel)
theorem s83_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_3 := ClosedCusp.Dyadic244.Wheel.B83S3.paid

def s83_4 := job83.block.steps[4]'(by decide +kernel)
def caps83_4 : List (ℕ×ℕ) := [(9192,1416),(9280,1429),(9368,1442),(9484,1457),(9632,1475),(9708,1485),(9784,1497),(9812,1501),(9944,1517),(9960,1521),(10056,1536),(10092,1543),(10176,1554),(10340,1573),(10508,1598),(10672,1619)]
theorem s83_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_4 := ClosedCusp.Dyadic244.Wheel.B83S4.paid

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
theorem s84_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_0 := ClosedCusp.Dyadic244.Wheel.B84S0.paid

def s84_1 := job84.block.steps[1]'(by decide +kernel)
def caps84_1 : List (ℕ×ℕ) := [(8904,1374),(8964,1384),(9036,1396),(9124,1407),(9224,1420),(9328,1436),(9364,1441),(9420,1448),(9440,1452),(9492,1458),(9568,1468),(9688,1481),(9796,1499),(9932,1515),(10056,1536),(10092,1543)]
theorem s84_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_1 := ClosedCusp.Dyadic244.Wheel.B84S1.paid

def s84_2 := job84.block.steps[2]'(by decide +kernel)
def caps84_2 : List (ℕ×ℕ) := [(8700,1343),(8804,1359),(8908,1375),(9000,1392),(9120,1406),(9124,1407),(9204,1417),(9256,1425),(9280,1429),(9320,1434),(9364,1441),(9456,1454),(9568,1468),(9712,1486),(9828,1504)]
theorem s84_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_2 := ClosedCusp.Dyadic244.Wheel.B84S2.paid

def s84_3 := job84.block.steps[3]'(by decide +kernel)
def caps84_3 : List (ℕ×ℕ) := [(8232,1280),(8324,1292),(8416,1307),(8532,1321),(8672,1339),(8684,1340),(8764,1355),(8820,1360),(8856,1367),(8952,1382),(8964,1384),(9060,1397),(9072,1400),(9160,1413),(9280,1429),(9420,1448),(9568,1468)]
theorem s84_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_3 := ClosedCusp.Dyadic244.Wheel.B84S3.paid

def s84_4 := job84.block.steps[4]'(by decide +kernel)
def caps84_4 : List (ℕ×ℕ) := [(7804,1217),(7896,1229),(7992,1244),(8080,1259),(8188,1273),(8204,1276),(8256,1284),(8304,1290),(8324,1292),(8400,1302),(8444,1308),(8492,1315),(8600,1328),(8720,1346),(8832,1364),(8960,1383),(9072,1400)]
theorem s84_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_4 := ClosedCusp.Dyadic244.Wheel.B84S4.paid

def s84_5 := job84.block.steps[5]'(by decide +kernel)
def caps84_5 : List (ℕ×ℕ) := [(7728,1207),(7804,1217),(7896,1229),(7992,1244),(8080,1259),(8120,1264),(8176,1271),(8232,1280),(8300,1289),(8380,1299),(8476,1312),(8592,1327),(8600,1328)]
theorem s84_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_5 := ClosedCusp.Dyadic244.Wheel.B84S5.paid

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
def caps85_0 : List (ℕ×ℕ) := [(7600,1186),(7656,1195),(7712,1204),(7800,1215),(7896,1229),(7984,1242),(8024,1249),(8076,1257),(8124,1265),(8184,1272),(8240,1282),(8300,1289),(8384,1300),(8480,1313),(8512,1318)]
theorem s85_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_0 := ClosedCusp.Dyadic244.Wheel.B85S0.paid

def s85_1 := job85.block.steps[1]'(by decide +kernel)
def caps85_1 : List (ℕ×ℕ) := [(7364,1160),(7412,1164),(7492,1172),(7592,1184),(7692,1200),(7800,1215),(7872,1226),(7920,1232),(7940,1235),(7948,1237),(8024,1249),(8100,1261),(8188,1273),(8268,1286),(8368,1298)]
theorem s85_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_1 := ClosedCusp.Dyadic244.Wheel.B85S1.paid

def s85_2 := job85.block.steps[2]'(by decide +kernel)
def caps85_2 : List (ℕ×ℕ) := [(6996,1103),(7056,1111),(7108,1120),(7156,1128),(7180,1130),(7240,1140),(7300,1148),(7348,1157),(7360,1159),(7392,1161),(7428,1166),(7488,1171),(7528,1179),(7576,1182),(7648,1193),(7728,1207),(7760,1209),(7832,1219),(7940,1235),(8048,1253),(8164,1270)]
theorem s85_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_2 := ClosedCusp.Dyadic244.Wheel.B85S2.paid

def s85_3 := job85.block.steps[3]'(by decide +kernel)
def caps85_3 : List (ℕ×ℕ) := [(6648,1053),(6692,1059),(6752,1067),(6820,1077),(6892,1088),(6976,1099),(6988,1102),(7028,1108),(7072,1113),(7076,1114),(7112,1121),(7156,1128),(7204,1135),(7260,1142),(7320,1151),(7332,1154),(7392,1161),(7492,1172),(7608,1188),(7720,1206),(7728,1207)]
theorem s85_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_3 := ClosedCusp.Dyadic244.Wheel.B85S3.paid

def s85_4 := job85.block.steps[4]'(by decide +kernel)
def caps85_4 : List (ℕ×ℕ) := [(6484,1028),(6540,1034),(6580,1043),(6636,1050),(6692,1059),(6752,1067),(6812,1076),(6820,1077),(6852,1080),(6880,1086),(6892,1088),(6916,1091),(6960,1097),(7004,1104),(7044,1110),(7088,1117),(7132,1124),(7188,1131),(7240,1140),(7300,1148),(7320,1151)]
theorem s85_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_4 := ClosedCusp.Dyadic244.Wheel.B85S4.paid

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
end ClosedCusp.Dyadic244.Exec
