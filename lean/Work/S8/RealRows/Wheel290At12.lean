import RowWheel
import S8.RealRows.ActualS8Row290
import Caps67u1
import Caps67u4
import CapsGroup113
import CapsGroup97
namespace ClosedCusp.HighWheel.Wheel290At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row290
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ133K0 : List (ℕ×ℕ) := [(4620,748),(4720,768),(4816,783),(4928,800),(5044,819),(5176,837),(5332,860),(5496,886),(5656,906),(5724,913),(5732,915),(5808,927),(5888,940),(5968,951),(5992,953),(6096,970),(6208,987),(6248,992),(6328,1005),(6468,1024),(6556,1037),(6612,1047),(6780,1070),(6908,1090),(6928,1092),(6972,1098),(7168,1129),(7364,1160),(7636,1192),(7940,1235),(8260,1285),(8664,1337),(8668,1338)]
theorem paidJ133K0 : PrimeHeightJob row job133 (job133.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ133K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K0
def capsJ134K1 : List (ℕ×ℕ) := [(3782,619),(3920,640),(4052,663),(4208,685),(4386,712),(4606,742),(4626,745),(4714,760),(4770,770),(4806,777),(4924,792),(5042,811),(5186,831),(5344,854),(5546,880),(5762,913),(5910,934)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ135K0 : List (ℕ×ℕ) := [(3072,511),(3158,528),(3260,542),(3360,560),(3504,577),(3660,602),(3736,613),(3812,625),(3842,629),(3912,638),(4010,655),(4036,660),(4106,671),(4230,687),(4254,692),(4366,708),(4504,731),(4536,734),(4656,754),(4822,779),(5012,807),(5250,839),(5534,878),(5612,888)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
def capsJ136K0 : List (ℕ×ℕ) := [(2722,460),(2826,475),(2952,493),(3102,515),(3246,541),(3312,549),(3390,563),(3410,566),(3500,576),(3618,595),(3666,603),(3750,615),(3908,637),(4060,664),(4246,690),(4436,720),(4508,732)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ136K1 : List (ℕ×ℕ) := [(2454,414),(2480,419),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3576,591),(3714,611),(3894,635),(3966,647)]
theorem paidJ136K1 : PrimeHeightJob row job136 (job136.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K1
def capsJ137K0 : List (ℕ×ℕ) := [(2004,349),(2050,356),(2114,364),(2186,375),(2284,388),(2386,405),(2450,413),(2490,423),(2532,430),(2590,438),(2604,442),(2644,448),(2702,457),(2740,462),(2774,467),(2870,480),(2906,485),(2972,495),(2982,496),(3108,516),(3216,537),(3347,556),(3512,579),(3630,597)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ138K0 : List (ℕ×ℕ) := [(1832,322),(1872,326),(1902,333),(1956,339),(2000,348),(2050,356),(2120,365),(2194,377),(2226,381),(2260,386),(2310,391),(2312,392),(2360,400),(2404,407),(2430,409),(2483,420),(2536,431),(2598,440),(2650,450),(2722,460),(2808,472),(2916,487)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
def capsJ138K1 : List (ℕ×ℕ) := [(1630,287),(1672,292),(1722,300),(1770,309),(1820,318),(1876,327),(1940,337),(1944,338),(1958,340),(1966,342),(1982,344),(1992,346),(2000,348),(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2064,358),(2072,359),(2086,361),(2120,365),(2154,370),(2168,372),(2190,376),(2198,378),(2246,383),(2318,393),(2386,405),(2466,417),(2536,431),(2614,443),(2670,451)]
theorem paidJ138K1 : PrimeHeightJob row job138 (job138.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab .leaf .leaf)
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K1
def capsJ139K0 : List (ℕ×ℕ) := [(1370,240),(1456,253),(1488,259),(1535,267),(1572,279),(1584,281),(1602,283),(1610,285),(1622,286),(1650,289),(1688,295),(1692,296),(1742,304),(1750,305),(1764,308),(1772,310),(1784,313),(1802,314),(1824,319),(1828,320),(1854,324),(1890,329),(1896,331),(1919,334),(1940,337),(1958,340),(1994,347),(2020,352),(2034,354),(2079,361),(2102,363),(2132,367),(2148,369),(2226,381),(2326,395),(2348,399)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ140K0 : List (ℕ×ℕ) := [(1262,221),(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1412,247),(1442,251),(1476,257),(1502,263),(1535,267),(1542,273),(1546,274),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1610,285),(1630,287),(1652,290),(1682,294),(1706,299),(1742,304),(1772,310),(1806,315),(1830,321),(1872,326),(1890,329)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ140K1 : List (ℕ×ℕ) := [(1068,189),(1080,191),(1092,193),(1106,195),(1122,198),(1134,201),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1286,226),(1320,230),(1346,235),(1376,241),(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1566,277),(1580,280),(1602,283),(1630,287),(1672,292),(1706,299),(1750,305),(1784,313),(1797,314)]
theorem paidJ140K1 : PrimeHeightJob row job140 (job140.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K1
def capsJ141K0 : List (ℕ×ℕ) := [(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1080,191),(1122,198),(1164,205),(1212,213),(1266,222),(1332,232),(1398,244),(1470,256),(1526,265)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
end ClosedCusp.HighWheel.Wheel290At12
