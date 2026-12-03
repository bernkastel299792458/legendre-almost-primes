import LegendreP2.Proofs.H28.TotientTable

import MaskLegacyTotientRange

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientSlice2304 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2304+i) :=
  totientRange_sound totientTable totientUnit 2304 64 (by decide +kernel) i h
theorem totientSlice2368 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2368+i) :=
  totientRange_sound totientTable totientUnit 2368 64 (by decide +kernel) i h
theorem totientSlice2432 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2432+i) :=
  totientRange_sound totientTable totientUnit 2432 64 (by decide +kernel) i h
theorem totientSlice2496 (i : ℕ) (h : i<64) : totientRowOK totientTable totientUnit (2496+i) :=
  totientRange_sound totientTable totientUnit 2496 64 (by decide +kernel) i h
end LegendreP2.Proofs.H28
