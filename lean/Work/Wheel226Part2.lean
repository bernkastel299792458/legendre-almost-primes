import CapsGroup109
import CapsGroup113
import CapsGroup127
import S8WheelTransfer
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w70_0 := job226_70.block.steps[0]
private def w70_0_bounds : List (ℕ × ℕ) := [(2946,491),(2972,495),(2990,499),(3002,502),(3014,504),(3034,506),(3056,509),(3086,513),(3126,519),(3140,523),(3158,528),(3180,531),(3204,534),(3222,538)]
theorem w70_0_paid : PrimeHeightJob Block16.row job226_70 w70_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w70_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w70_0_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w70_1 := job226_70.block.steps[1]
private def w70_1_bounds : List (ℕ × ℕ) := [(2826,475),(2838,477),(2846,479),(2870,480),(2892,484),(2928,488),(2934,489),(2952,493),(2960,494),(2982,496),(2994,500),(3010,503),(3024,505),(3034,506),(3066,510),(3102,515),(3131,520)]
theorem w70_1_paid : PrimeHeightJob Block16.row job226_70 w70_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w70_1_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w70_1_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w70_2 := job226_70.block.steps[2]
private def w70_2_bounds : List (ℕ × ℕ) := [(2736,461),(2762,465),(2792,469),(2816,473),(2826,475),(2840,478),(2870,480),(2880,482),(2906,485),(2934,489),(2946,491),(2986,498),(3024,505)]
theorem w70_2_paid : PrimeHeightJob Block16.row job226_70 w70_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w70_2_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w70_2_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w70_3 := job226_70.block.steps[3]
private def w70_3_bounds : List (ℕ × ℕ) := [(2640,447),(2650,450),(2674,452),(2694,456),(2722,460),(2740,462),(2750,464),(2751,465),(2774,467),(2792,469),(2802,471),(2826,475),(2870,480),(2910,486)]
theorem w70_3_paid : PrimeHeightJob Block16.row job226_70 w70_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w70_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w70_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w70_4 := job226_70.block.steps[4]
private def w70_4_bounds : List (ℕ × ℕ) := [(2582,436),(2590,438),(2602,441),(2614,443),(2630,445),(2644,448),(2650,450),(2670,451),(2686,454),(2702,457),(2722,460),(2746,463),(2774,467),(2808,472)]
theorem w70_4_paid : PrimeHeightJob Block16.row job226_70 w70_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w70_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w70_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w70_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w71_0 := job226_71.block.steps[0]
private def w71_0_bounds : List (ℕ × ℕ) := [(2536,431),(2556,433),(2586,437),(2604,442),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462)]
theorem w71_0_paid : PrimeHeightJob Block16.row job226_71 w71_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w71_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w71_0_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w71_1 := job226_71.block.steps[1]
private def w71_1_bounds : List (ℕ × ℕ) := [(2462,416),(2483,420),(2492,424),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457)]
theorem w71_1_paid : PrimeHeightJob Block16.row job226_71 w71_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w71_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w71_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w71_2 := job226_71.block.steps[2]
private def w71_2_bounds : List (ℕ × ℕ) := [(2366,401),(2386,405),(2410,408),(2444,412),(2476,418),(2492,424),(2506,427),(2528,429),(2556,433),(2586,437),(2614,443)]
theorem w71_2_paid : PrimeHeightJob Block16.row job226_71 w71_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w71_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w71_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w71_3 := job226_71.block.steps[3]
private def w71_3_bounds : List (ℕ × ℕ) := [(2284,388),(2312,392),(2330,396),(2360,400),(2386,405),(2430,409),(2462,416),(2484,422),(2502,426),(2528,429)]
theorem w71_3_paid : PrimeHeightJob Block16.row job226_71 w71_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w71_3_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w71_3_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w71_4 := job226_71.block.steps[4]
private def w71_4_bounds : List (ℕ × ℕ) := [(2198,378),(2220,380),(2252,384),(2284,388),(2288,389),(2318,393),(2330,396),(2352,399),(2376,403),(2386,405),(2440,411)]
theorem w71_4_paid : PrimeHeightJob Block16.row job226_71 w71_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w71_4_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w71_4_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w71_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w72_0 := job226_72.block.steps[0]
private def w72_0_bounds : List (ℕ × ℕ) := [(2194,377),(2202,379),(2226,381),(2256,385),(2274,387),(2296,390),(2310,391),(2342,398)]
theorem w72_0_paid : PrimeHeightJob Block16.row job226_72 w72_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w72_0_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w72_0_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w72_1 := job226_72.block.steps[1]
private def w72_1_bounds : List (ℕ × ℕ) := [(2114,364),(2132,367),(2154,370),(2178,374),(2186,375),(2198,378),(2220,380),(2226,381),(2252,384),(2260,386),(2288,389),(2326,395)]
theorem w72_1_paid : PrimeHeightJob Block16.row job226_72 w72_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w72_1_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w72_1_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w72_2 := job226_72.block.steps[2]
private def w72_2_bounds : List (ℕ × ℕ) := [(2034,354),(2036,355),(2050,356),(2064,358),(2072,359),(2076,360),(2086,361),(2100,362),(2102,363),(2116,364),(2126,366),(2132,367),(2136,368),(2148,369),(2154,370),(2160,371),(2172,373),(2178,374),(2186,375),(2194,377),(2198,378),(2220,380),(2252,384)]
theorem w72_2_paid : PrimeHeightJob Block16.row job226_72 w72_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w72_2_bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=w72_2_bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w72_2_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w73_8 := job226_73.block.steps[8]
private def w73_8_bounds : List (ℕ × ℕ) := [(1376,241),(1398,244),(1421,248),(1448,252),(1476,257),(1496,261)]
theorem w73_8_paid : PrimeHeightJob Block16.row job226_73 w73_8 := by
  have sub := List.Sublist.subset (by decide +kernel : w73_8_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w73_8_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w73_8_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w74_0 := job226_74.block.steps[0]
private def w74_0_bounds : List (ℕ × ℕ) := [(1370,240),(1386,242),(1410,246),(1436,250),(1456,253)]
theorem w74_0_paid : PrimeHeightJob Block16.row job226_74 w74_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w74_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w74_0_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w74_1 := job226_74.block.steps[1]
private def w74_1_bounds : List (ℕ × ℕ) := [(1320,230),(1344,234),(1362,237),(1376,241),(1398,244),(1421,248),(1448,252)]
theorem w74_1_paid : PrimeHeightJob Block16.row job226_74 w74_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w74_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w74_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w74_2 := job226_74.block.steps[2]
private def w74_2_bounds : List (ℕ × ℕ) := [(1268,223),(1286,226),(1314,229),(1344,234),(1362,237),(1386,242)]
theorem w74_2_paid : PrimeHeightJob Block16.row job226_74 w74_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w74_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w74_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w74_3 := job226_74.block.steps[3]
private def w74_3_bounds : List (ℕ × ℕ) := [(1230,216),(1248,219),(1268,223),(1286,226),(1314,229),(1344,234)]
theorem w74_3_paid : PrimeHeightJob Block16.row job226_74 w74_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w74_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w74_3_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w74_4 := job226_74.block.steps[4]
private def w74_4_bounds : List (ℕ × ℕ) := [(1180,207),(1194,210),(1212,213),(1230,216),(1248,219),(1268,223),(1286,226)]
theorem w74_4_paid : PrimeHeightJob Block16.row job226_74 w74_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w74_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w74_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w74_5 := job226_74.block.steps[5]
private def w74_5_bounds : List (ℕ × ℕ) := [(1164,205),(1180,207),(1194,210),(1212,213),(1230,216),(1248,219)]
theorem w74_5_paid : PrimeHeightJob Block16.row job226_74 w74_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w74_5_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w74_5_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w74_5_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w75_0 := job226_75.block.steps[0]
private def w75_0_bounds : List (ℕ × ℕ) := [(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1232,217)]
theorem w75_0_paid : PrimeHeightJob Block16.row job226_75 w75_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w75_0_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w75_0_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w75_1 := job226_75.block.steps[1]
private def w75_1_bounds : List (ℕ × ℕ) := [(1092,193),(1106,195),(1116,197),(1124,199),(1134,201),(1136,202),(1148,203),(1164,205),(1186,208),(1202,212)]
theorem w75_1_paid : PrimeHeightJob Block16.row job226_75 w75_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w75_1_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w75_1_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w75_2 := job226_75.block.steps[2]
private def w75_2_bounds : List (ℕ × ℕ) := [(1050,187),(1056,188),(1066,189),(1080,191),(1098,194),(1116,197),(1130,200),(1148,203),(1172,206)]
theorem w75_2_paid : PrimeHeightJob Block16.row job226_75 w75_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w75_2_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w75_2_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w75_3 := job226_75.block.steps[3]
private def w75_3_bounds : List (ℕ × ℕ) := [(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1084,192),(1110,196)]
theorem w75_3_paid : PrimeHeightJob Block16.row job226_75 w75_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w75_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w75_3_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w75_4 := job226_75.block.steps[4]
private def w75_4_bounds : List (ℕ × ℕ) := [(998,178),(1010,180),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190)]
theorem w75_4_paid : PrimeHeightJob Block16.row job226_75 w75_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w75_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w75_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w75_4_paid
end ClosedCusp.WheelCells
