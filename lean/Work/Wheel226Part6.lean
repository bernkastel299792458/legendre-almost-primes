import CapsGroup109
import S8WheelTransfer
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w91_0 := job226_91.block.steps[0]
private def w91_0_bounds : List (ℕ × ℕ) := [(90,21),(94,22),(100,23)]
theorem w91_0_paid : PrimeHeightJob Block16.row job226_91 w91_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w91_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w91_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w91_1 := job226_91.block.steps[1]
private def w91_1_bounds : List (ℕ × ℕ) := [(90,21),(94,22)]
theorem w91_1_paid : PrimeHeightJob Block16.row job226_91 w91_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w91_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w91_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w91_2 := job226_91.block.steps[2]
private def w91_2_bounds : List (ℕ × ℕ) := [(90,21)]
theorem w91_2_paid : PrimeHeightJob Block16.row job226_91 w91_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w91_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w91_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w91_2_paid
end ClosedCusp.WheelCells
