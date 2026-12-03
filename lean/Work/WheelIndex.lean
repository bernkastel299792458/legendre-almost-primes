import Wheel29
import Wheel30
import LegendreP2.Final.Low66

namespace LegendreP2.Proofs.H25.WheelAssembly
open LegendreP2.Proofs.G25
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
/-- Match the actual unpaid set of Final.Low66 and the exact frozen wheel selector. -/
def remainingWheel (i : Fin 38) : List ℕ :=
  (LegendreP2.Final.s9Unpaid i).filter fun j =>
    ((packedRow i).codes[j]?).any fun c => recipeNumber c == 0

theorem checked29 : (remainingWheel 29).toFinset = Wheel29.batch.indices := by decide +kernel
theorem checked30 : (remainingWheel 30).toFinset = Wheel30.batch.indices := by decide +kernel
end LegendreP2.Proofs.H25.WheelAssembly
