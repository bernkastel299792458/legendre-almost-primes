import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 96..191. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P1
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c32 : scanMaxList 11 ps19 1536 3 (3*32) (hi19c.getD 32 []) = true := by decide +kernel
#time
theorem c33 : scanMaxList 11 ps19 1536 3 (3*33) (hi19c.getD 33 []) = true := by decide +kernel
#time
theorem c34 : scanMaxList 11 ps19 1536 3 (3*34) (hi19c.getD 34 []) = true := by decide +kernel
#time
theorem c35 : scanMaxList 11 ps19 1536 3 (3*35) (hi19c.getD 35 []) = true := by decide +kernel
#time
theorem c36 : scanMaxList 11 ps19 1536 3 (3*36) (hi19c.getD 36 []) = true := by decide +kernel
#time
theorem c37 : scanMaxList 11 ps19 1536 3 (3*37) (hi19c.getD 37 []) = true := by decide +kernel
#time
theorem c38 : scanMaxList 11 ps19 1536 3 (3*38) (hi19c.getD 38 []) = true := by decide +kernel
#time
theorem c39 : scanMaxList 11 ps19 1536 3 (3*39) (hi19c.getD 39 []) = true := by decide +kernel
#time
theorem c40 : scanMaxList 11 ps19 1536 3 (3*40) (hi19c.getD 40 []) = true := by decide +kernel
#time
theorem c41 : scanMaxList 11 ps19 1536 3 (3*41) (hi19c.getD 41 []) = true := by decide +kernel
#time
theorem c42 : scanMaxList 11 ps19 1536 3 (3*42) (hi19c.getD 42 []) = true := by decide +kernel
#time
theorem c43 : scanMaxList 11 ps19 1536 3 (3*43) (hi19c.getD 43 []) = true := by decide +kernel
#time
theorem c44 : scanMaxList 11 ps19 1536 3 (3*44) (hi19c.getD 44 []) = true := by decide +kernel
#time
theorem c45 : scanMaxList 11 ps19 1536 3 (3*45) (hi19c.getD 45 []) = true := by decide +kernel
#time
theorem c46 : scanMaxList 11 ps19 1536 3 (3*46) (hi19c.getD 46 []) = true := by decide +kernel
#time
theorem c47 : scanMaxList 11 ps19 1536 3 (3*47) (hi19c.getD 47 []) = true := by decide +kernel
#time
theorem c48 : scanMaxList 11 ps19 1536 3 (3*48) (hi19c.getD 48 []) = true := by decide +kernel
#time
theorem c49 : scanMaxList 11 ps19 1536 3 (3*49) (hi19c.getD 49 []) = true := by decide +kernel
#time
theorem c50 : scanMaxList 11 ps19 1536 3 (3*50) (hi19c.getD 50 []) = true := by decide +kernel
#time
theorem c51 : scanMaxList 11 ps19 1536 3 (3*51) (hi19c.getD 51 []) = true := by decide +kernel
#time
theorem c52 : scanMaxList 11 ps19 1536 3 (3*52) (hi19c.getD 52 []) = true := by decide +kernel
#time
theorem c53 : scanMaxList 11 ps19 1536 3 (3*53) (hi19c.getD 53 []) = true := by decide +kernel
#time
theorem c54 : scanMaxList 11 ps19 1536 3 (3*54) (hi19c.getD 54 []) = true := by decide +kernel
#time
theorem c55 : scanMaxList 11 ps19 1536 3 (3*55) (hi19c.getD 55 []) = true := by decide +kernel
#time
theorem c56 : scanMaxList 11 ps19 1536 3 (3*56) (hi19c.getD 56 []) = true := by decide +kernel
#time
theorem c57 : scanMaxList 11 ps19 1536 3 (3*57) (hi19c.getD 57 []) = true := by decide +kernel
#time
theorem c58 : scanMaxList 11 ps19 1536 3 (3*58) (hi19c.getD 58 []) = true := by decide +kernel
#time
theorem c59 : scanMaxList 11 ps19 1536 3 (3*59) (hi19c.getD 59 []) = true := by decide +kernel
#time
theorem c60 : scanMaxList 11 ps19 1536 3 (3*60) (hi19c.getD 60 []) = true := by decide +kernel
#time
theorem c61 : scanMaxList 11 ps19 1536 3 (3*61) (hi19c.getD 61 []) = true := by decide +kernel
#time
theorem c62 : scanMaxList 11 ps19 1536 3 (3*62) (hi19c.getD 62 []) = true := by decide +kernel
#time
theorem c63 : scanMaxList 11 ps19 1536 3 (3*63) (hi19c.getD 63 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 32 ≤ k) (h2 : k < 64) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P1
