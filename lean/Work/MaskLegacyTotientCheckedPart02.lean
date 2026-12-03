import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice512 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (512+i) :=
  totientRange_sound totientTable totientUnit 512 64 (by decide +kernel) i h
theorem totientSlice576 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (576+i) :=
  totientRange_sound totientTable totientUnit 576 64 (by decide +kernel) i h
theorem totientSlice640 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (640+i) :=
  totientRange_sound totientTable totientUnit 640 64 (by decide +kernel) i h
theorem totientSlice704 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (704+i) :=
  totientRange_sound totientTable totientUnit 704 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
