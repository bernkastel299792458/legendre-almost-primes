import RowWheel
import S8.RealRows.ActualS8Row306
import Caps67u1
import Caps67u4
import CapsGroup109
import CapsGroup97
namespace ClosedCusp.HighWheel.Wheel306At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row306
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ139K0 : List (ℕ×ℕ) := [(4048,669),(4200,690),(4384,718),(4628,751),(4640,755),(4816,783),(4876,792),(5008,813),(5108,825),(5188,840),(5236,846),(5344,862),(5488,884),(5532,889),(5760,921),(5764,922),(5856,935),(6012,958),(6024,960),(6216,988),(6292,1000),(6420,1018),(6520,1033),(6648,1053),(6908,1090),(7200,1133),(7388,1161)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ139K1 : List (ℕ×ℕ) := [(3750,615),(3894,635),(4040,661),(4208,685),(4396,713),(4626,745),(4710,758),(4802,776),(4878,785),(4908,791),(5032,809),(5064,813),(5180,829),(5328,853),(5534,878),(5756,912),(6006,948),(6284,988),(6470,1013)]
theorem paidJ139K1 : PrimeHeightJob row job139 (job139.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K1
def capsJ140K0 : List (ℕ×ℕ) := [(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4710,758),(4924,792),(5176,828),(5450,869),(5764,915),(5880,929)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ141K0 : List (ℕ×ℕ) := [(2750,464),(2840,478),(2972,495),(3116,518),(3262,543),(3416,567),(3510,578),(3586,593),(3618,595),(3684,607),(3796,623),(3924,641),(4060,664),(4230,687),(4396,713),(4620,743),(4640,749)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(2360,400),(2380,404),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3108,516),(3182,532),(3278,545),(3372,561),(3504,577),(3648,600),(3812,625),(3995,652),(4206,684),(4224,686)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ142K0 : List (ℕ×ℕ) := [(1936,336),(1988,345),(2034,354),(2100,362),(2178,374),(2284,388),(2390,406),(2406,407),(2454,414),(2496,425),(2528,429),(2552,432),(2604,442),(2670,451),(2740,462),(2820,474),(2828,476),(2928,488),(2940,490),(3048,507),(3158,528),(3288,547),(3428,569),(3586,593),(3680,606)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ143K0 : List (ℕ×ℕ) := [(1828,320),(1872,326),(1922,334),(1970,343),(2020,352),(2086,361),(2172,373),(2260,386),(2284,388),(2312,392),(2347,399),(2360,400),(2430,409),(2483,420),(2536,431),(2598,440),(2650,450),(2722,460),(2808,472),(2921,487)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab .leaf .leaf)
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(1566,277),(1630,287),(1700,298),(1742,304),(1772,310),(1802,314),(1854,324),(1855,325),(1902,333),(1919,334),(1944,338),(1947,339),(1984,345),(2004,349),(2020,352),(2064,358),(2120,365),(2132,367),(2160,371),(2168,372),(2198,378),(2202,379),(2226,381),(2256,385),(2310,391),(2326,395),(2406,407),(2429,409),(2483,420),(2568,435),(2650,450),(2750,464),(2772,466)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ144K0 : List (ℕ×ℕ) := [(1232,217),(1248,219),(1266,222),(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1412,247),(1442,251),(1476,257),(1502,263),(1535,267),(1542,273),(1546,274),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1610,285),(1630,287),(1652,290),(1682,294),(1706,299),(1742,304),(1772,310),(1806,315),(1830,321),(1872,326),(1902,333),(1956,339),(2000,348),(2050,356),(2120,365),(2194,377),(2310,391),(2318,393)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ145K0 : List (ℕ×ℕ) := [(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1412,247),(1448,252),(1482,258),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1770,309),(1812,316),(1840,323)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1410,246),(1460,255),(1512,264),(1542,273),(1572,279),(1606,284),(1652,290),(1706,299),(1764,308),(1816,317)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ146K0 : List (ℕ×ℕ) := [(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(930,166),(960,171),(994,177),(1022,183),(1056,188),(1106,195),(1152,204),(1202,212),(1266,222),(1332,232),(1410,246),(1460,255)]
theorem paidJ146K0 : PrimeHeightJob row job146 (job146.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K0
end ClosedCusp.HighWheel.Wheel306At12
