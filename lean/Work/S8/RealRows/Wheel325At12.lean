import RowWheel
import S8.RealRows.ActualS8Row325
import Caps67u1
import Caps67u4
import Caps73u1
import CapsGroup113
import CapsGroup127
import CapsGroup97
namespace ClosedCusp.HighWheel.Wheel325At12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row325
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ140K0 : List (ℕ×ℕ) := [(4684,765),(4748,773),(4816,783),(4908,796),(5000,811),(5108,825),(5220,844),(5344,862),(5484,883),(5544,891),(5596,897),(5656,906),(5732,915),(5808,927),(5856,935),(5888,940),(5992,953),(6060,967),(6096,970),(6208,987),(6300,1001),(6328,1005),(6468,1024),(6568,1041),(6612,1047),(6780,1070),(6880,1086),(6972,1098),(6980,1100),(7168,1129),(7364,1160),(7636,1192),(7940,1235),(8260,1285),(8324,1292)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl (.slab .leaf .leaf)
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ141K0 : List (ℕ×ℕ) := [(4334,702),(4436,720),(4566,738),(4714,760),(4860,783),(5032,809),(5068,814),(5136,824),(5228,836),(5324,852),(5446,868),(5462,870),(5524,877),(5592,885),(5732,908),(5910,934),(6102,963),(6336,994),(6579,1033)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl (.slab .leaf .leaf)
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(3782,619),(3894,635),(4010,655),(4126,674),(4254,692),(4412,715),(4482,727),(4566,738),(4606,742),(4646,752),(4734,765),(4800,775),(4838,780),(4956,797),(5004,805),(5082,816),(5234,837),(5396,862),(5616,889),(5836,924),(5937,936)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl (.slab .leaf .leaf)
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ142K0 : List (ℕ×ℕ) := [(2940,490),(2960,494),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4360,707),(4512,733),(4710,758),(4924,792),(5136,824)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ143K0 : List (ℕ×ℕ) := [(2772,466),(2774,467),(2780,468),(2792,469),(2802,471),(2808,472),(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2892,484),(2928,488),(2960,494),(2990,499),(3014,504),(3054,508),(3102,515),(3140,523),(3162,529),(3186,533),(3216,537),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3766,617),(3894,635),(4020,657),(4032,659)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(2330,396),(2352,399),(2376,403),(2406,407),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443),(2640,447),(2674,452),(2712,458),(2750,464),(2802,471),(2870,480),(2946,491),(3014,504),(3108,516),(3182,532),(3278,545),(3372,561),(3504,577),(3648,600),(3812,625)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ144K0 : List (ℕ×ℕ) := [(1866,325),(1892,330),(1932,335),(1966,342),(2000,348),(2034,354),(2076,360),(2132,367),(2154,370),(2172,373),(2194,377),(2220,380),(2256,385),(2284,388),(2310,391),(2360,400),(2380,404),(2430,409),(2483,420),(2536,431),(2598,440),(2650,450),(2712,458),(2722,460),(2808,472),(2924,487),(3048,507),(3162,529),(3170,530)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl (.slab .leaf .leaf)
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ145K0 : List (ℕ×ℕ) := [(1828,320),(1854,324),(1882,328),(1902,333),(1940,337),(1970,343),(2004,349),(2036,355),(2076,360),(2120,365),(2132,367),(2148,369),(2154,370),(2172,373),(2194,377),(2220,380),(2256,385),(2310,391),(2360,400),(2429,409),(2483,420),(2490,423)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl (.slab .leaf .leaf)
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(1500,262),(1535,267),(1562,276),(1584,281),(1610,285),(1652,290),(1700,298),(1722,300),(1734,303),(1756,306),(1772,310),(1784,313),(1806,315),(1812,316),(1824,319),(1832,322),(1850,323),(1872,326),(1892,330),(1922,334),(1940,337),(1956,339),(1988,345),(2010,350),(2016,351),(2050,356),(2100,362),(2114,364),(2160,371),(2226,381),(2318,393),(2430,409),(2456,415)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps113u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps113u1.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl (.slab .leaf .leaf)
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ146K0 : List (ℕ×ℕ) := [(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1412,247),(1448,252),(1482,258),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1580,280),(1590,282),(1606,284),(1630,287),(1662,291),(1696,297),(1734,303),(1770,309),(1812,316),(1850,323),(1892,330),(1944,338),(1955,339)]
theorem paidJ146K0 : PrimeHeightJob row job146 (job146.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K0
def capsJ146K1 : List (ℕ×ℕ) := [(1172,206),(1190,209),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1412,247),(1448,252),(1482,258),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1579,280)]
theorem paidJ146K1 : PrimeHeightJob row job146 (job146.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K1
def capsJ147K0 : List (ℕ×ℕ) := [(932,167),(952,170),(968,173),(990,176),(1010,180),(1026,184),(1050,187),(1080,191),(1110,196),(1136,202),(1180,207),(1220,215),(1266,222),(1320,230),(1370,240),(1430,249),(1490,260),(1535,267)]
theorem paidJ147K0 : PrimeHeightJob row job147 (job147.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K0
end ClosedCusp.HighWheel.Wheel325At12
