import LegendreP2.Proofs.H25.FutureWheel37Ext19P0
import LegendreP2.Proofs.H25.FutureWheel37Ext19P1
import LegendreP2.Proofs.H25.FutureWheel37Ext19P2
import LegendreP2.Proofs.H25.FutureWheel37Ext19P3
import LegendreP2.Proofs.H25.FutureWheel37Ext19P4
import LegendreP2.Proofs.H25.FutureWheel37Ext19P5
import LegendreP2.Proofs.H25.FutureWheel37Ext19P6
import LegendreP2.Proofs.H25.FutureWheel37Ext19P7
import LegendreP2.Proofs.H25.FutureWheel37Ext19P8
import LegendreP2.Proofs.H25.FutureWheel37Ext19P9
import LegendreP2.Proofs.H25.FutureWheel37Ext19P10
import LegendreP2.Proofs.H25.FutureWheel37Ext19P11
import LegendreP2.Proofs.H25.FutureWheel37Ext19P12
import LegendreP2.Proofs.H25.FutureWheel37Ext19P13
import LegendreP2.Proofs.H25.FutureWheel37Ext19P14
import LegendreP2.Proofs.H25.FutureWheel37Ext19P15

/-! S9 §5, L9 (row 37). Exact all-translate tables of the wheel 19# = 9699690:
maxima for the widths 0..1535 and minima for the widths 0..107. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19
open LegendreP2.Skeleton LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Sieve
open LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem m0 : scanMinList 11 ps19 1536 3 (3*0) (lo19c.getD 0 []) = true := by decide +kernel
#time
theorem m1 : scanMinList 11 ps19 1536 3 (3*1) (lo19c.getD 1 []) = true := by decide +kernel
#time
theorem m2 : scanMinList 11 ps19 1536 3 (3*2) (lo19c.getD 2 []) = true := by decide +kernel
#time
theorem m3 : scanMinList 11 ps19 1536 3 (3*3) (lo19c.getD 3 []) = true := by decide +kernel
#time
theorem m4 : scanMinList 11 ps19 1536 3 (3*4) (lo19c.getD 4 []) = true := by decide +kernel
#time
theorem m5 : scanMinList 11 ps19 1536 3 (3*5) (lo19c.getD 5 []) = true := by decide +kernel
#time
theorem m6 : scanMinList 11 ps19 1536 3 (3*6) (lo19c.getD 6 []) = true := by decide +kernel
#time
theorem m7 : scanMinList 11 ps19 1536 3 (3*7) (lo19c.getD 7 []) = true := by decide +kernel
#time
theorem m8 : scanMinList 11 ps19 1536 3 (3*8) (lo19c.getD 8 []) = true := by decide +kernel
#time
theorem m9 : scanMinList 11 ps19 1536 3 (3*9) (lo19c.getD 9 []) = true := by decide +kernel
#time
theorem m10 : scanMinList 11 ps19 1536 3 (3*10) (lo19c.getD 10 []) = true := by decide +kernel
#time
theorem m11 : scanMinList 11 ps19 1536 3 (3*11) (lo19c.getD 11 []) = true := by decide +kernel
#time
theorem m12 : scanMinList 11 ps19 1536 3 (3*12) (lo19c.getD 12 []) = true := by decide +kernel
#time
theorem m13 : scanMinList 11 ps19 1536 3 (3*13) (lo19c.getD 13 []) = true := by decide +kernel
#time
theorem m14 : scanMinList 11 ps19 1536 3 (3*14) (lo19c.getD 14 []) = true := by decide +kernel
#time
theorem m15 : scanMinList 11 ps19 1536 3 (3*15) (lo19c.getD 15 []) = true := by decide +kernel
#time
theorem m16 : scanMinList 11 ps19 1536 3 (3*16) (lo19c.getD 16 []) = true := by decide +kernel
#time
theorem m17 : scanMinList 11 ps19 1536 3 (3*17) (lo19c.getD 17 []) = true := by decide +kernel
#time
theorem m18 : scanMinList 11 ps19 1536 3 (3*18) (lo19c.getD 18 []) = true := by decide +kernel
#time
theorem m19 : scanMinList 11 ps19 1536 3 (3*19) (lo19c.getD 19 []) = true := by decide +kernel
#time
theorem m20 : scanMinList 11 ps19 1536 3 (3*20) (lo19c.getD 20 []) = true := by decide +kernel
#time
theorem m21 : scanMinList 11 ps19 1536 3 (3*21) (lo19c.getD 21 []) = true := by decide +kernel
#time
theorem m22 : scanMinList 11 ps19 1536 3 (3*22) (lo19c.getD 22 []) = true := by decide +kernel
#time
theorem m23 : scanMinList 11 ps19 1536 3 (3*23) (lo19c.getD 23 []) = true := by decide +kernel
#time
theorem m24 : scanMinList 11 ps19 1536 3 (3*24) (lo19c.getD 24 []) = true := by decide +kernel
#time
theorem m25 : scanMinList 11 ps19 1536 3 (3*25) (lo19c.getD 25 []) = true := by decide +kernel
#time
theorem m26 : scanMinList 11 ps19 1536 3 (3*26) (lo19c.getD 26 []) = true := by decide +kernel
#time
theorem m27 : scanMinList 11 ps19 1536 3 (3*27) (lo19c.getD 27 []) = true := by decide +kernel
#time
theorem m28 : scanMinList 11 ps19 1536 3 (3*28) (lo19c.getD 28 []) = true := by decide +kernel
#time
theorem m29 : scanMinList 11 ps19 1536 3 (3*29) (lo19c.getD 29 []) = true := by decide +kernel
#time
theorem m30 : scanMinList 11 ps19 1536 3 (3*30) (lo19c.getD 30 []) = true := by decide +kernel
#time
theorem m31 : scanMinList 11 ps19 1536 3 (3*31) (lo19c.getD 31 []) = true := by decide +kernel
#time
theorem m32 : scanMinList 11 ps19 1536 3 (3*32) (lo19c.getD 32 []) = true := by decide +kernel
#time
theorem m33 : scanMinList 11 ps19 1536 3 (3*33) (lo19c.getD 33 []) = true := by decide +kernel
#time
theorem m34 : scanMinList 11 ps19 1536 3 (3*34) (lo19c.getD 34 []) = true := by decide +kernel
#time
theorem m35 : scanMinList 11 ps19 1536 3 (3*35) (lo19c.getD 35 []) = true := by decide +kernel

theorem allMin (k : ℕ) (h : k < 36) :
    scanMinList 11 ps19 1536 3 (3*k) (lo19c.getD k []) = true := by
  interval_cases k
  exacts [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35]

theorem allMax (k : ℕ) (h : k < 512) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  by_cases h0 : k < 32
  · exact FutureWheel37Ext19P0.all k (by omega) h0
  by_cases h1 : k < 64
  · exact FutureWheel37Ext19P1.all k (by omega) h1
  by_cases h2 : k < 96
  · exact FutureWheel37Ext19P2.all k (by omega) h2
  by_cases h3 : k < 128
  · exact FutureWheel37Ext19P3.all k (by omega) h3
  by_cases h4 : k < 160
  · exact FutureWheel37Ext19P4.all k (by omega) h4
  by_cases h5 : k < 192
  · exact FutureWheel37Ext19P5.all k (by omega) h5
  by_cases h6 : k < 224
  · exact FutureWheel37Ext19P6.all k (by omega) h6
  by_cases h7 : k < 256
  · exact FutureWheel37Ext19P7.all k (by omega) h7
  by_cases h8 : k < 288
  · exact FutureWheel37Ext19P8.all k (by omega) h8
  by_cases h9 : k < 320
  · exact FutureWheel37Ext19P9.all k (by omega) h9
  by_cases h10 : k < 352
  · exact FutureWheel37Ext19P10.all k (by omega) h10
  by_cases h11 : k < 384
  · exact FutureWheel37Ext19P11.all k (by omega) h11
  by_cases h12 : k < 416
  · exact FutureWheel37Ext19P12.all k (by omega) h12
  by_cases h13 : k < 448
  · exact FutureWheel37Ext19P13.all k (by omega) h13
  by_cases h14 : k < 480
  · exact FutureWheel37Ext19P14.all k (by omega) h14
  by_cases h15 : k < 512
  · exact FutureWheel37Ext19P15.all k (by omega) h15
  omega

theorem ub19 : UB ps19.prod 0 hi19 :=
  UB_flatten (c := 3) hi19c 0 (by decide +kernel) (fun k hk => by
    rw [Nat.zero_add]
    exact scanMaxList_ub ps19_prime _ _ (allMax k (by simpa [hi19c] using hk)))

theorem lb19 : LB ps19.prod 0 lo19 :=
  LB_flatten (c := 3) lo19c 0 (by decide +kernel) (fun k hk => by
    rw [Nat.zero_add]
    exact scanMinList_lb ps19_prime _ _ (allMin k (by simpa [lo19c] using hk)))

end LegendreP2.Proofs.H25.FutureWheel37Ext19
