import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice768 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (768+i) :=
  totientRange_sound totientTable totientUnit 768 64 (by decide +kernel) i h
theorem totientSlice832 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (832+i) :=
  totientRange_sound totientTable totientUnit 832 64 (by decide +kernel) i h
theorem totientSlice896 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (896+i) :=
  totientRange_sound totientTable totientUnit 896 64 (by decide +kernel) i h
theorem totientSlice960 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (960+i) :=
  totientRange_sound totientTable totientUnit 960 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
