import LegendreP2.Proofs.H28.WheelPrefix

/-! U2t, S7 §I. Scaled wheel-prefix errors from 0 to 210. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Proofs.G28

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem bound210_128 : SliceBound 210 48 (-270) 318 0 128 (-54) :=
  wheelSlice_extend 210 48 (-270) 318 0 128 (0) (-54)
    (wheelSlice_zero 210 48 (-270) 318 (by decide) (by decide)) (by decide +kernel)

theorem bound210_210 : SliceBound 210 48 (-270) 318 0 210 (0) :=
  wheelSlice_extend 210 48 (-270) 318 128 82 (-54) (0)
    bound210_128 (by decide +kernel)

theorem wheelPrefix210 : WheelPrefixBounds 210 48 (-270) 318 :=
  wheelPrefix_sound 210 48 (-270) 318 (by decide) bound210_210

#print axioms wheelPrefix210

end LegendreP2.Proofs.H28
