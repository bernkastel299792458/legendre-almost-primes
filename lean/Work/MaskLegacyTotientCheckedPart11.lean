import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice2816 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2816+i) :=
  totientRange_sound totientTable totientUnit 2816 64 (by decide +kernel) i h
theorem totientSlice2880 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2880+i) :=
  totientRange_sound totientTable totientUnit 2880 64 (by decide +kernel) i h
theorem totientSlice2944 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2944+i) :=
  totientRange_sound totientTable totientUnit 2944 64 (by decide +kernel) i h
theorem totientSlice3008 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (3008+i) :=
  totientRange_sound totientTable totientUnit 3008 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
