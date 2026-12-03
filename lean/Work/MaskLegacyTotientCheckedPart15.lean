import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice3840 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3840+i) :=
  totientRange_sound totientTable totientUnit 3840 64 (by decide +kernel) i h
theorem totientSlice3904 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3904+i) :=
  totientRange_sound totientTable totientUnit 3904 64 (by decide +kernel) i h
theorem totientSlice3968 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3968+i) :=
  totientRange_sound totientTable totientUnit 3968 64 (by decide +kernel) i h
theorem totientSlice4032 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (4032+i) :=
  totientRange_sound totientTable totientUnit 4032 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
