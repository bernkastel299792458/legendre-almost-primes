import Mertens.Range86000001Input
namespace DusartWork.Range86000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge96 : Span 9274 mask 85960019 86000001 3565420292775144 3565448813535841 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2905227137803/1000000000000) (2905252590715/1000000000000) (18269857865848/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 9274 mask 85960019 86000001 3565420292775144 3565448813535841 :=
  edge96
end DusartWork.Range86000001
