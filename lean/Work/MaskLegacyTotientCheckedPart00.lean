import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice0 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (0+i) :=
  totientRange_sound totientTable totientUnit 0 64 (by decide +kernel) i h
theorem totientSlice64 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (64+i) :=
  totientRange_sound totientTable totientUnit 64 64 (by decide +kernel) i h
theorem totientSlice128 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (128+i) :=
  totientRange_sound totientTable totientUnit 128 64 (by decide +kernel) i h
theorem totientSlice192 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (192+i) :=
  totientRange_sound totientTable totientUnit 192 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
