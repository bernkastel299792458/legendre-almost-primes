import CapsGroup109
import S8WheelTransfer
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w86_0 := job226_86.block.steps[0]
private def w86_0_bounds : List (ℕ × ℕ) := [(210,43),(216,45)]
theorem w86_0_paid : PrimeHeightJob Block16.row job226_86 w86_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w86_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w86_0_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w86_1 := job226_86.block.steps[1]
private def w86_1_bounds : List (ℕ × ℕ) := [(196,41),(200,42),(210,43)]
theorem w86_1_paid : PrimeHeightJob Block16.row job226_86 w86_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w86_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w86_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w86_2 := job226_86.block.steps[2]
private def w86_2_bounds : List (ℕ × ℕ) := [(188,40),(196,41),(200,42),(210,43)]
theorem w86_2_paid : PrimeHeightJob Block16.row job226_86 w86_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w86_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w86_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w86_3 := job226_86.block.steps[3]
private def w86_3_bounds : List (ℕ × ℕ) := [(186,39),(188,40),(196,41)]
theorem w86_3_paid : PrimeHeightJob Block16.row job226_86 w86_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w86_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w86_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w86_4 := job226_86.block.steps[4]
private def w86_4_bounds : List (ℕ × ℕ) := [(176,37),(182,38),(186,39),(188,40)]
theorem w86_4_paid : PrimeHeightJob Block16.row job226_86 w86_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w86_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w86_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w86_5 := job226_86.block.steps[5]
private def w86_5_bounds : List (ℕ × ℕ) := [(176,37),(182,38)]
theorem w86_5_paid : PrimeHeightJob Block16.row job226_86 w86_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w86_5_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w86_5_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w86_5_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w87_0 := job226_87.block.steps[0]
private def w87_0_bounds : List (ℕ × ℕ) := [(168,36),(176,37),(182,38)]
theorem w87_0_paid : PrimeHeightJob Block16.row job226_87 w87_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w87_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w87_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w87_1 := job226_87.block.steps[1]
private def w87_1_bounds : List (ℕ × ℕ) := [(162,35),(168,36),(176,37)]
theorem w87_1_paid : PrimeHeightJob Block16.row job226_87 w87_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w87_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w87_1_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w87_2 := job226_87.block.steps[2]
private def w87_2_bounds : List (ℕ × ℕ) := [(158,34),(162,35),(168,36)]
theorem w87_2_paid : PrimeHeightJob Block16.row job226_87 w87_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w87_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w87_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w87_3 := job226_87.block.steps[3]
private def w87_3_bounds : List (ℕ × ℕ) := [(156,33),(158,34),(162,35)]
theorem w87_3_paid : PrimeHeightJob Block16.row job226_87 w87_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w87_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w87_3_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w87_4 := job226_87.block.steps[4]
private def w87_4_bounds : List (ℕ × ℕ) := [(152,32),(156,33)]
theorem w87_4_paid : PrimeHeightJob Block16.row job226_87 w87_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w87_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w87_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w87_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w88_0 := job226_88.block.steps[0]
private def w88_0_bounds : List (ℕ × ℕ) := [(146,31),(152,32),(156,33)]
theorem w88_0_paid : PrimeHeightJob Block16.row job226_88 w88_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w88_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w88_0_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w88_1 := job226_88.block.steps[1]
private def w88_1_bounds : List (ℕ × ℕ) := [(140,30),(146,31),(152,32)]
theorem w88_1_paid : PrimeHeightJob Block16.row job226_88 w88_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w88_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w88_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w88_2 := job226_88.block.steps[2]
private def w88_2_bounds : List (ℕ × ℕ) := [(136,29),(140,30),(146,31)]
theorem w88_2_paid : PrimeHeightJob Block16.row job226_88 w88_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w88_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w88_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w88_3 := job226_88.block.steps[3]
private def w88_3_bounds : List (ℕ × ℕ) := [(130,28),(136,29),(140,30)]
theorem w88_3_paid : PrimeHeightJob Block16.row job226_88 w88_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w88_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w88_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w88_4 := job226_88.block.steps[4]
private def w88_4_bounds : List (ℕ × ℕ) := [(130,28),(136,29)]
theorem w88_4_paid : PrimeHeightJob Block16.row job226_88 w88_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w88_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w88_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w88_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w89_0 := job226_89.block.steps[0]
private def w89_0_bounds : List (ℕ × ℕ) := [(126,27),(130,28),(136,29)]
theorem w89_0_paid : PrimeHeightJob Block16.row job226_89 w89_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w89_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w89_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
def w89_1 := job226_89.block.steps[1]
private def w89_1_bounds : List (ℕ × ℕ) := [(126,27),(130,28)]
theorem w89_1_paid : PrimeHeightJob Block16.row job226_89 w89_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w89_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w89_1_bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w89_2 := job226_89.block.steps[2]
private def w89_2_bounds : List (ℕ × ℕ) := [(120,26),(126,27)]
theorem w89_2_paid : PrimeHeightJob Block16.row job226_89 w89_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w89_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w89_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w89_3 := job226_89.block.steps[3]
private def w89_3_bounds : List (ℕ × ℕ) := [(114,25),(120,26),(126,27)]
theorem w89_3_paid : PrimeHeightJob Block16.row job226_89 w89_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w89_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w89_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab .leaf .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w89_4 := job226_89.block.steps[4]
private def w89_4_bounds : List (ℕ × ℕ) := [(110,24),(114,25),(120,26)]
theorem w89_4_paid : PrimeHeightJob Block16.row job226_89 w89_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w89_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w89_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w89_5 := job226_89.block.steps[5]
private def w89_5_bounds : List (ℕ × ℕ) := [(110,24),(114,25)]
theorem w89_5_paid : PrimeHeightJob Block16.row job226_89 w89_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w89_5_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w89_5_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w89_5_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w90_0 := job226_90.block.steps[0]
private def w90_0_bounds : List (ℕ × ℕ) := [(110,24),(114,25)]
theorem w90_0_paid : PrimeHeightJob Block16.row job226_90 w90_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w90_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w90_0_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w90_1 := job226_90.block.steps[1]
private def w90_1_bounds : List (ℕ × ℕ) := [(110,24)]
theorem w90_1_paid : PrimeHeightJob Block16.row job226_90 w90_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w90_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w90_1_bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w90_2 := job226_90.block.steps[2]
private def w90_2_bounds : List (ℕ × ℕ) := [(100,23),(110,24)]
theorem w90_2_paid : PrimeHeightJob Block16.row job226_90 w90_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w90_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w90_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w90_3 := job226_90.block.steps[3]
private def w90_3_bounds : List (ℕ × ℕ) := [(94,22),(100,23)]
theorem w90_3_paid : PrimeHeightJob Block16.row job226_90 w90_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w90_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w90_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w90_4 := job226_90.block.steps[4]
private def w90_4_bounds : List (ℕ × ℕ) := [(94,22),(100,23)]
theorem w90_4_paid : PrimeHeightJob Block16.row job226_90 w90_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w90_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w90_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.slab .leaf (.cut .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w90_4_paid
end ClosedCusp.WheelCells
