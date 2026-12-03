import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice1792 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1792+i) :=
  totientRange_sound totientTable totientUnit 1792 64 (by decide +kernel) i h
theorem totientSlice1856 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1856+i) :=
  totientRange_sound totientTable totientUnit 1856 64 (by decide +kernel) i h
theorem totientSlice1920 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1920+i) :=
  totientRange_sound totientTable totientUnit 1920 64 (by decide +kernel) i h
theorem totientSlice1984 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1984+i) :=
  totientRange_sound totientTable totientUnit 1984 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
