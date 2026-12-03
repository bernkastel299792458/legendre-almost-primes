import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice2048 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2048+i) :=
  totientRange_sound totientTable totientUnit 2048 64 (by decide +kernel) i h
theorem totientSlice2112 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2112+i) :=
  totientRange_sound totientTable totientUnit 2112 64 (by decide +kernel) i h
theorem totientSlice2176 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2176+i) :=
  totientRange_sound totientTable totientUnit 2176 64 (by decide +kernel) i h
theorem totientSlice2240 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2240+i) :=
  totientRange_sound totientTable totientUnit 2240 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
