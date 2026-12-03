import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice3072 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3072+i) :=
  totientRange_sound totientTable totientUnit 3072 64 (by decide +kernel) i h
theorem totientSlice3136 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3136+i) :=
  totientRange_sound totientTable totientUnit 3136 64 (by decide +kernel) i h
theorem totientSlice3200 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3200+i) :=
  totientRange_sound totientTable totientUnit 3200 64 (by decide +kernel) i h
theorem totientSlice3264 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3264+i) :=
  totientRange_sound totientTable totientUnit 3264 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
