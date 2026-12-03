import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice1024 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1024+i) :=
  totientRange_sound totientTable totientUnit 1024 64 (by decide +kernel) i h
theorem totientSlice1088 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1088+i) :=
  totientRange_sound totientTable totientUnit 1088 64 (by decide +kernel) i h
theorem totientSlice1152 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1152+i) :=
  totientRange_sound totientTable totientUnit 1152 64 (by decide +kernel) i h
theorem totientSlice1216 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (1216+i) :=
  totientRange_sound totientTable totientUnit 1216 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
