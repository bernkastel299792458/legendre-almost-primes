import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice2560 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2560+i) :=
  totientRange_sound totientTable totientUnit 2560 64 (by decide +kernel) i h
theorem totientSlice2624 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2624+i) :=
  totientRange_sound totientTable totientUnit 2624 64 (by decide +kernel) i h
theorem totientSlice2688 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2688+i) :=
  totientRange_sound totientTable totientUnit 2688 64 (by decide +kernel) i h
theorem totientSlice2752 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2752+i) :=
  totientRange_sound totientTable totientUnit 2752 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
