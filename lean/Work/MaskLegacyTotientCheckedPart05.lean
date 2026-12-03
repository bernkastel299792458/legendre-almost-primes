import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice1280 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1280+i) :=
  totientRange_sound totientTable totientUnit 1280 64 (by decide +kernel) i h
theorem totientSlice1344 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1344+i) :=
  totientRange_sound totientTable totientUnit 1344 64 (by decide +kernel) i h
theorem totientSlice1408 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1408+i) :=
  totientRange_sound totientTable totientUnit 1408 64 (by decide +kernel) i h
theorem totientSlice1472 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1472+i) :=
  totientRange_sound totientTable totientUnit 1472 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
