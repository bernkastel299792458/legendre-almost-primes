import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice1536 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1536+i) :=
  totientRange_sound totientTable totientUnit 1536 64 (by decide +kernel) i h
theorem totientSlice1600 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1600+i) :=
  totientRange_sound totientTable totientUnit 1600 64 (by decide +kernel) i h
theorem totientSlice1664 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1664+i) :=
  totientRange_sound totientTable totientUnit 1664 64 (by decide +kernel) i h
theorem totientSlice1728 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1728+i) :=
  totientRange_sound totientTable totientUnit 1728 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
