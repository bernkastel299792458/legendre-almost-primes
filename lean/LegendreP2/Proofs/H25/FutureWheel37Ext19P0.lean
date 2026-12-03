import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 0..95. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P0
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c0 : scanMaxList 11 ps19 1536 3 (3*0) (hi19c.getD 0 []) = true := by decide +kernel
#time
theorem c1 : scanMaxList 11 ps19 1536 3 (3*1) (hi19c.getD 1 []) = true := by decide +kernel
#time
theorem c2 : scanMaxList 11 ps19 1536 3 (3*2) (hi19c.getD 2 []) = true := by decide +kernel
#time
theorem c3 : scanMaxList 11 ps19 1536 3 (3*3) (hi19c.getD 3 []) = true := by decide +kernel
#time
theorem c4 : scanMaxList 11 ps19 1536 3 (3*4) (hi19c.getD 4 []) = true := by decide +kernel
#time
theorem c5 : scanMaxList 11 ps19 1536 3 (3*5) (hi19c.getD 5 []) = true := by decide +kernel
#time
theorem c6 : scanMaxList 11 ps19 1536 3 (3*6) (hi19c.getD 6 []) = true := by decide +kernel
#time
theorem c7 : scanMaxList 11 ps19 1536 3 (3*7) (hi19c.getD 7 []) = true := by decide +kernel
#time
theorem c8 : scanMaxList 11 ps19 1536 3 (3*8) (hi19c.getD 8 []) = true := by decide +kernel
#time
theorem c9 : scanMaxList 11 ps19 1536 3 (3*9) (hi19c.getD 9 []) = true := by decide +kernel
#time
theorem c10 : scanMaxList 11 ps19 1536 3 (3*10) (hi19c.getD 10 []) = true := by decide +kernel
#time
theorem c11 : scanMaxList 11 ps19 1536 3 (3*11) (hi19c.getD 11 []) = true := by decide +kernel
#time
theorem c12 : scanMaxList 11 ps19 1536 3 (3*12) (hi19c.getD 12 []) = true := by decide +kernel
#time
theorem c13 : scanMaxList 11 ps19 1536 3 (3*13) (hi19c.getD 13 []) = true := by decide +kernel
#time
theorem c14 : scanMaxList 11 ps19 1536 3 (3*14) (hi19c.getD 14 []) = true := by decide +kernel
#time
theorem c15 : scanMaxList 11 ps19 1536 3 (3*15) (hi19c.getD 15 []) = true := by decide +kernel
#time
theorem c16 : scanMaxList 11 ps19 1536 3 (3*16) (hi19c.getD 16 []) = true := by decide +kernel
#time
theorem c17 : scanMaxList 11 ps19 1536 3 (3*17) (hi19c.getD 17 []) = true := by decide +kernel
#time
theorem c18 : scanMaxList 11 ps19 1536 3 (3*18) (hi19c.getD 18 []) = true := by decide +kernel
#time
theorem c19 : scanMaxList 11 ps19 1536 3 (3*19) (hi19c.getD 19 []) = true := by decide +kernel
#time
theorem c20 : scanMaxList 11 ps19 1536 3 (3*20) (hi19c.getD 20 []) = true := by decide +kernel
#time
theorem c21 : scanMaxList 11 ps19 1536 3 (3*21) (hi19c.getD 21 []) = true := by decide +kernel
#time
theorem c22 : scanMaxList 11 ps19 1536 3 (3*22) (hi19c.getD 22 []) = true := by decide +kernel
#time
theorem c23 : scanMaxList 11 ps19 1536 3 (3*23) (hi19c.getD 23 []) = true := by decide +kernel
#time
theorem c24 : scanMaxList 11 ps19 1536 3 (3*24) (hi19c.getD 24 []) = true := by decide +kernel
#time
theorem c25 : scanMaxList 11 ps19 1536 3 (3*25) (hi19c.getD 25 []) = true := by decide +kernel
#time
theorem c26 : scanMaxList 11 ps19 1536 3 (3*26) (hi19c.getD 26 []) = true := by decide +kernel
#time
theorem c27 : scanMaxList 11 ps19 1536 3 (3*27) (hi19c.getD 27 []) = true := by decide +kernel
#time
theorem c28 : scanMaxList 11 ps19 1536 3 (3*28) (hi19c.getD 28 []) = true := by decide +kernel
#time
theorem c29 : scanMaxList 11 ps19 1536 3 (3*29) (hi19c.getD 29 []) = true := by decide +kernel
#time
theorem c30 : scanMaxList 11 ps19 1536 3 (3*30) (hi19c.getD 30 []) = true := by decide +kernel
#time
theorem c31 : scanMaxList 11 ps19 1536 3 (3*31) (hi19c.getD 31 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 0 ≤ k) (h2 : k < 32) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P0
