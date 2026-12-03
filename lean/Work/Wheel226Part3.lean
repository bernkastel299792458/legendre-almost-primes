import CapsGroup109
import CapsGroup113
import S8WheelTransfer
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w76_0 := job226_76.block.steps[0]
private def w76_0_bounds : List (ℕ × ℕ) := [(980,175),(994,177),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187)]
theorem w76_0_paid : PrimeHeightJob Block16.row job226_76 w76_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w76_0_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w76_0_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w76_1 := job226_76.block.steps[1]
private def w76_1_bounds : List (ℕ × ℕ) := [(952,170),(968,173),(990,176),(1010,180),(1026,184),(1050,187)]
theorem w76_1_paid : PrimeHeightJob Block16.row job226_76 w76_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w76_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w76_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w76_2 := job226_76.block.steps[2]
private def w76_2_bounds : List (ℕ × ℕ) := [(908,164),(912,165),(930,166),(952,170),(976,174),(998,178)]
theorem w76_2_paid : PrimeHeightJob Block16.row job226_76 w76_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w76_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w76_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w76_3 := job226_76.block.steps[3]
private def w76_3_bounds : List (ℕ × ℕ) := [(876,159),(886,160),(900,162),(912,165),(932,167),(960,171)]
theorem w76_3_paid : PrimeHeightJob Block16.row job226_76 w76_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w76_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w76_3_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w76_4 := job226_76.block.steps[4]
private def w76_4_bounds : List (ℕ × ℕ) := [(848,154),(852,155),(860,156),(866,157),(872,158),(876,159),(886,160),(900,162),(912,165),(932,167)]
theorem w76_4_paid : PrimeHeightJob Block16.row job226_76 w76_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w76_4_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w76_4_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w76_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w77_0 := job226_77.block.steps[0]
private def w77_0_bounds : List (ℕ × ℕ) := [(848,154),(860,156),(872,158),(876,159),(886,160),(900,162)]
theorem w77_0_paid : PrimeHeightJob Block16.row job226_77 w77_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w77_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w77_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w77_1 := job226_77.block.steps[1]
private def w77_1_bounds : List (ℕ × ℕ) := [(815,149),(818,150),(828,151),(838,152),(848,154),(860,156),(872,158),(890,161)]
theorem w77_1_paid : PrimeHeightJob Block16.row job226_77 w77_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w77_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w77_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w77_2 := job226_77.block.steps[2]
private def w77_2_bounds : List (ℕ × ℕ) := [(788,143),(800,145),(810,147),(815,149),(818,150),(828,151),(838,152),(848,154),(860,156)]
theorem w77_2_paid : PrimeHeightJob Block16.row job226_77 w77_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w77_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w77_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w77_3 := job226_77.block.steps[3]
private def w77_3_bounds : List (ℕ × ℕ) := [(761,139),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151)]
theorem w77_3_paid : PrimeHeightJob Block16.row job226_77 w77_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w77_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w77_3_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w77_4 := job226_77.block.steps[4]
private def w77_4_bounds : List (ℕ × ℕ) := [(732,134),(738,135),(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145)]
theorem w77_4_paid : PrimeHeightJob Block16.row job226_77 w77_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w77_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w77_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w77_5 := job226_77.block.steps[5]
private def w77_5_bounds : List (ℕ × ℕ) := [(726,133),(732,134),(738,135),(744,136),(750,137),(756,138),(768,140)]
theorem w77_5_paid : PrimeHeightJob Block16.row job226_77 w77_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w77_5_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w77_5_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w77_5_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w78_0 := job226_78.block.steps[0]
private def w78_0_bounds : List (ℕ × ℕ) := [(702,129),(708,130),(714,131),(720,132),(726,133),(732,134),(738,135),(750,137),(761,139)]
theorem w78_0_paid : PrimeHeightJob Block16.row job226_78 w78_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w78_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w78_0_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w78_1 := job226_78.block.steps[1]
private def w78_1_bounds : List (ℕ × ℕ) := [(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135)]
theorem w78_1_paid : PrimeHeightJob Block16.row job226_78 w78_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w78_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w78_1_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w78_2 := job226_78.block.steps[2]
private def w78_2_bounds : List (ℕ × ℕ) := [(656,121),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131)]
theorem w78_2_paid : PrimeHeightJob Block16.row job226_78 w78_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w78_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w78_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w78_3 := job226_78.block.steps[3]
private def w78_3_bounds : List (ℕ × ℕ) := [(630,116),(642,118),(650,120),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127)]
theorem w78_3_paid : PrimeHeightJob Block16.row job226_78 w78_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w78_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w78_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w78_4 := job226_78.block.steps[4]
private def w78_4_bounds : List (ℕ × ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(660,122)]
theorem w78_4_paid : PrimeHeightJob Block16.row job226_78 w78_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w78_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w78_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w78_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w79_0 := job226_79.block.steps[0]
private def w79_0_bounds : List (ℕ × ℕ) := [(608,113),(612,114),(620,115),(630,116),(642,118),(650,120)]
theorem w79_0_paid : PrimeHeightJob Block16.row job226_79 w79_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w79_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w79_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w79_1 := job226_79.block.steps[1]
private def w79_1_bounds : List (ℕ × ℕ) := [(586,109),(594,110),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118)]
theorem w79_1_paid : PrimeHeightJob Block16.row job226_79 w79_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w79_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w79_1_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w79_2 := job226_79.block.steps[2]
private def w79_2_bounds : List (ℕ × ℕ) := [(566,107),(576,108),(586,109),(594,110),(596,111),(608,113),(630,116)]
theorem w79_2_paid : PrimeHeightJob Block16.row job226_79 w79_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w79_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w79_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w79_3 := job226_79.block.steps[3]
private def w79_3_bounds : List (ℕ × ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(594,110),(596,111)]
theorem w79_3_paid : PrimeHeightJob Block16.row job226_79 w79_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w79_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w79_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w79_4 := job226_79.block.steps[4]
private def w79_4_bounds : List (ℕ × ℕ) := [(534,100),(546,102),(554,104),(560,105),(564,106),(566,107),(576,108)]
theorem w79_4_paid : PrimeHeightJob Block16.row job226_79 w79_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w79_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w79_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w79_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w80_0 := job226_80.block.steps[0]
private def w80_0_bounds : List (ℕ × ℕ) := [(524,99),(534,100),(540,101),(546,102),(552,103)]
theorem w80_0_paid : PrimeHeightJob Block16.row job226_80 w80_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w80_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w80_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w80_1 := job226_80.block.steps[1]
private def w80_1_bounds : List (ℕ × ℕ) := [(510,96),(516,97),(518,98),(524,99),(534,100),(546,102),(554,104)]
theorem w80_1_paid : PrimeHeightJob Block16.row job226_80 w80_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w80_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w80_1_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w80_2 := job226_80.block.steps[2]
private def w80_2_bounds : List (ℕ × ℕ) := [(492,93),(504,94),(510,96),(518,98),(524,99),(534,100)]
theorem w80_2_paid : PrimeHeightJob Block16.row job226_80 w80_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w80_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w80_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w80_3 := job226_80.block.steps[3]
private def w80_3_bounds : List (ℕ × ℕ) := [(476,90),(482,92),(492,93),(504,94),(506,95),(516,97)]
theorem w80_3_paid : PrimeHeightJob Block16.row job226_80 w80_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w80_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w80_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w80_4 := job226_80.block.steps[4]
private def w80_4_bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(476,90),(480,91),(492,93)]
theorem w80_4_paid : PrimeHeightJob Block16.row job226_80 w80_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w80_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w80_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w80_5 := job226_80.block.steps[5]
private def w80_5_bounds : List (ℕ × ℕ) := [(452,87),(462,88),(470,89),(480,91)]
theorem w80_5_paid : PrimeHeightJob Block16.row job226_80 w80_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w80_5_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w80_5_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w80_5_paid
end ClosedCusp.WheelCells
