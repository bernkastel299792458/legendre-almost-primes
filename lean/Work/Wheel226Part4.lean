import CapsGroup109
import CapsGroup113
import S8WheelTransfer
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w81_0 := job226_81.block.steps[0]
private def w81_0_bounds : List (ℕ × ℕ) := [(440,84),(450,86),(452,87),(462,88),(470,89),(476,90),(480,91)]
theorem w81_0_paid : PrimeHeightJob Block16.row job226_81 w81_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w81_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w81_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w81_1 := job226_81.block.steps[1]
private def w81_1_bounds : List (ℕ × ℕ) := [(426,81),(438,83),(446,85),(450,86),(452,87),(462,88)]
theorem w81_1_paid : PrimeHeightJob Block16.row job226_81 w81_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w81_1_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w81_1_bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w81_2 := job226_81.block.steps[2]
private def w81_2_bounds : List (ℕ × ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84)]
theorem w81_2_paid : PrimeHeightJob Block16.row job226_81 w81_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w81_2_bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=w81_2_bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w81_3 := job226_81.block.steps[3]
private def w81_3_bounds : List (ℕ × ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82)]
theorem w81_3_paid : PrimeHeightJob Block16.row job226_81 w81_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w81_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w81_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w81_4 := job226_81.block.steps[4]
private def w81_4_bounds : List (ℕ × ℕ) := [(392,75),(396,76),(398,77),(410,78)]
theorem w81_4_paid : PrimeHeightJob Block16.row job226_81 w81_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w81_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w81_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.slab .leaf (.cut .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w81_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w82_0 := job226_82.block.steps[0]
private def w82_0_bounds : List (ℕ × ℕ) := [(380,73),(390,74),(392,75),(396,76),(398,77),(410,78)]
theorem w82_0_paid : PrimeHeightJob Block16.row job226_82 w82_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w82_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w82_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
def w82_1 := job226_82.block.steps[1]
private def w82_1_bounds : List (ℕ × ℕ) := [(366,70),(372,71),(378,72),(390,74),(396,76)]
theorem w82_1_paid : PrimeHeightJob Block16.row job226_82 w82_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w82_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w82_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w82_2 := job226_82.block.steps[2]
private def w82_2_bounds : List (ℕ × ℕ) := [(354,68),(362,69),(366,70),(372,71),(378,72),(390,74)]
theorem w82_2_paid : PrimeHeightJob Block16.row job226_82 w82_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w82_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w82_2_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w82_3 := job226_82.block.steps[3]
private def w82_3_bounds : List (ℕ × ℕ) := [(346,66),(350,67),(354,68),(362,69),(372,71)]
theorem w82_3_paid : PrimeHeightJob Block16.row job226_82 w82_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w82_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w82_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w82_4 := job226_82.block.steps[4]
private def w82_4_bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(354,68)]
theorem w82_4_paid : PrimeHeightJob Block16.row job226_82 w82_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w82_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w82_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w82_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w83_0 := job226_83.block.steps[0]
private def w83_0_bounds : List (ℕ × ℕ) := [(330,64),(336,65),(346,66)]
theorem w83_0_paid : PrimeHeightJob Block16.row job226_83 w83_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w83_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w83_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w83_1 := job226_83.block.steps[1]
private def w83_1_bounds : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(336,65),(346,66)]
theorem w83_1_paid : PrimeHeightJob Block16.row job226_83 w83_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w83_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w83_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w83_2 := job226_83.block.steps[2]
private def w83_2_bounds : List (ℕ × ℕ) := [(304,60),(310,61),(318,62),(324,63),(330,64),(336,65)]
theorem w83_2_paid : PrimeHeightJob Block16.row job226_83 w83_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w83_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w83_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w83_3 := job226_83.block.steps[3]
private def w83_3_bounds : List (ℕ × ℕ) := [(296,58),(300,59),(304,60),(310,61),(318,62)]
theorem w83_3_paid : PrimeHeightJob Block16.row job226_83 w83_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w83_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w83_3_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w83_4 := job226_83.block.steps[4]
private def w83_4_bounds : List (ℕ × ℕ) := [(288,57),(296,58),(304,60)]
theorem w83_4_paid : PrimeHeightJob Block16.row job226_83 w83_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w83_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w83_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w83_5 := job226_83.block.steps[5]
private def w83_5_bounds : List (ℕ × ℕ) := [(288,57),(296,58)]
theorem w83_5_paid : PrimeHeightJob Block16.row job226_83 w83_5 := by
  have sub := List.Sublist.subset (by decide +kernel : w83_5_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w83_5_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w83_5_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w84_0 := job226_84.block.steps[0]
private def w84_0_bounds : List (ℕ × ℕ) := [(272,55),(278,56),(288,57),(300,59)]
theorem w84_0_paid : PrimeHeightJob Block16.row job226_84 w84_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w84_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w84_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w84_1 := job226_84.block.steps[1]
private def w84_1_bounds : List (ℕ × ℕ) := [(266,53),(270,54),(272,55),(278,56),(288,57)]
theorem w84_1_paid : PrimeHeightJob Block16.row job226_84 w84_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w84_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w84_1_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w84_2 := job226_84.block.steps[2]
private def w84_2_bounds : List (ℕ × ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55)]
theorem w84_2_paid : PrimeHeightJob Block16.row job226_84 w84_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w84_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w84_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w84_3 := job226_84.block.steps[3]
private def w84_3_bounds : List (ℕ × ℕ) := [(246,50),(252,51),(260,52),(266,53)]
theorem w84_3_paid : PrimeHeightJob Block16.row job226_84 w84_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w84_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w84_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w84_4 := job226_84.block.steps[4]
private def w84_4_bounds : List (ℕ × ℕ) := [(242,49),(246,50),(252,51)]
theorem w84_4_paid : PrimeHeightJob Block16.row job226_84 w84_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w84_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w84_4_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.slab .leaf (.cut .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w84_4_paid
end ClosedCusp.WheelCells
namespace ClosedCusp.WheelCells
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def w85_0 := job226_85.block.steps[0]
private def w85_0_bounds : List (ℕ × ℕ) := [(240,48),(242,49),(246,50),(252,51)]
theorem w85_0_paid : PrimeHeightJob Block16.row job226_85 w85_0 := by
  have sub := List.Sublist.subset (by decide +kernel : w85_0_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w85_0_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
def w85_1 := job226_85.block.steps[1]
private def w85_1_bounds : List (ℕ × ℕ) := [(230,47),(240,48),(246,50)]
theorem w85_1_paid : PrimeHeightJob Block16.row job226_85 w85_1 := by
  have sub := List.Sublist.subset (by decide +kernel : w85_1_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w85_1_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def w85_2 := job226_85.block.steps[2]
private def w85_2_bounds : List (ℕ × ℕ) := [(218,46),(230,47),(242,49)]
theorem w85_2_paid : PrimeHeightJob Block16.row job226_85 w85_2 := by
  have sub := List.Sublist.subset (by decide +kernel : w85_2_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w85_2_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def w85_3 := job226_85.block.steps[3]
private def w85_3_bounds : List (ℕ × ℕ) := [(211,44),(216,45),(218,46),(230,47)]
theorem w85_3_paid : PrimeHeightJob Block16.row job226_85 w85_3 := by
  have sub := List.Sublist.subset (by decide +kernel : w85_3_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w85_3_bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def w85_4 := job226_85.block.steps[4]
private def w85_4_bounds : List (ℕ × ℕ) := [(210,43),(216,45),(218,46)]
theorem w85_4_paid : PrimeHeightJob Block16.row job226_85 w85_4 := by
  have sub := List.Sublist.subset (by decide +kernel : w85_4_bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=w85_4_bounds) (fun c h => Caps109u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms w85_4_paid
end ClosedCusp.WheelCells
