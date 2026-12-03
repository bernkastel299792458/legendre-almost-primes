import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice3584 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3584+i) :=
  totientRange_sound totientTable totientUnit 3584 64 (by decide +kernel) i h
theorem totientSlice3648 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3648+i) :=
  totientRange_sound totientTable totientUnit 3648 64 (by decide +kernel) i h
theorem totientSlice3712 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3712+i) :=
  totientRange_sound totientTable totientUnit 3712 64 (by decide +kernel) i h
theorem totientSlice3776 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3776+i) :=
  totientRange_sound totientTable totientUnit 3776 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
