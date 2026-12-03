import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice3328 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3328+i) :=
  totientRange_sound totientTable totientUnit 3328 64 (by decide +kernel) i h
theorem totientSlice3392 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3392+i) :=
  totientRange_sound totientTable totientUnit 3392 64 (by decide +kernel) i h
theorem totientSlice3456 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3456+i) :=
  totientRange_sound totientTable totientUnit 3456 64 (by decide +kernel) i h
theorem totientSlice3520 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3520+i) :=
  totientRange_sound totientTable totientUnit 3520 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
