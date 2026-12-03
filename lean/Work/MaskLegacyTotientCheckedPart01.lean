import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice256 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (256+i) :=
  totientRange_sound totientTable totientUnit 256 64 (by decide +kernel) i h
theorem totientSlice320 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (320+i) :=
  totientRange_sound totientTable totientUnit 320 64 (by decide +kernel) i h
theorem totientSlice384 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (384+i) :=
  totientRange_sound totientTable totientUnit 384 64 (by decide +kernel) i h
theorem totientSlice448 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (448+i) :=
  totientRange_sound totientTable totientUnit 448 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
