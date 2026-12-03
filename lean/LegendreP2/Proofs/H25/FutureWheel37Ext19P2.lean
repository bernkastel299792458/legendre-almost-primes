import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 192..287. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P2
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c64 : scanMaxList 11 ps19 1536 3 (3*64) (hi19c.getD 64 []) = true := by decide +kernel
#time
theorem c65 : scanMaxList 11 ps19 1536 3 (3*65) (hi19c.getD 65 []) = true := by decide +kernel
#time
theorem c66 : scanMaxList 11 ps19 1536 3 (3*66) (hi19c.getD 66 []) = true := by decide +kernel
#time
theorem c67 : scanMaxList 11 ps19 1536 3 (3*67) (hi19c.getD 67 []) = true := by decide +kernel
#time
theorem c68 : scanMaxList 11 ps19 1536 3 (3*68) (hi19c.getD 68 []) = true := by decide +kernel
#time
theorem c69 : scanMaxList 11 ps19 1536 3 (3*69) (hi19c.getD 69 []) = true := by decide +kernel
#time
theorem c70 : scanMaxList 11 ps19 1536 3 (3*70) (hi19c.getD 70 []) = true := by decide +kernel
#time
theorem c71 : scanMaxList 11 ps19 1536 3 (3*71) (hi19c.getD 71 []) = true := by decide +kernel
#time
theorem c72 : scanMaxList 11 ps19 1536 3 (3*72) (hi19c.getD 72 []) = true := by decide +kernel
#time
theorem c73 : scanMaxList 11 ps19 1536 3 (3*73) (hi19c.getD 73 []) = true := by decide +kernel
#time
theorem c74 : scanMaxList 11 ps19 1536 3 (3*74) (hi19c.getD 74 []) = true := by decide +kernel
#time
theorem c75 : scanMaxList 11 ps19 1536 3 (3*75) (hi19c.getD 75 []) = true := by decide +kernel
#time
theorem c76 : scanMaxList 11 ps19 1536 3 (3*76) (hi19c.getD 76 []) = true := by decide +kernel
#time
theorem c77 : scanMaxList 11 ps19 1536 3 (3*77) (hi19c.getD 77 []) = true := by decide +kernel
#time
theorem c78 : scanMaxList 11 ps19 1536 3 (3*78) (hi19c.getD 78 []) = true := by decide +kernel
#time
theorem c79 : scanMaxList 11 ps19 1536 3 (3*79) (hi19c.getD 79 []) = true := by decide +kernel
#time
theorem c80 : scanMaxList 11 ps19 1536 3 (3*80) (hi19c.getD 80 []) = true := by decide +kernel
#time
theorem c81 : scanMaxList 11 ps19 1536 3 (3*81) (hi19c.getD 81 []) = true := by decide +kernel
#time
theorem c82 : scanMaxList 11 ps19 1536 3 (3*82) (hi19c.getD 82 []) = true := by decide +kernel
#time
theorem c83 : scanMaxList 11 ps19 1536 3 (3*83) (hi19c.getD 83 []) = true := by decide +kernel
#time
theorem c84 : scanMaxList 11 ps19 1536 3 (3*84) (hi19c.getD 84 []) = true := by decide +kernel
#time
theorem c85 : scanMaxList 11 ps19 1536 3 (3*85) (hi19c.getD 85 []) = true := by decide +kernel
#time
theorem c86 : scanMaxList 11 ps19 1536 3 (3*86) (hi19c.getD 86 []) = true := by decide +kernel
#time
theorem c87 : scanMaxList 11 ps19 1536 3 (3*87) (hi19c.getD 87 []) = true := by decide +kernel
#time
theorem c88 : scanMaxList 11 ps19 1536 3 (3*88) (hi19c.getD 88 []) = true := by decide +kernel
#time
theorem c89 : scanMaxList 11 ps19 1536 3 (3*89) (hi19c.getD 89 []) = true := by decide +kernel
#time
theorem c90 : scanMaxList 11 ps19 1536 3 (3*90) (hi19c.getD 90 []) = true := by decide +kernel
#time
theorem c91 : scanMaxList 11 ps19 1536 3 (3*91) (hi19c.getD 91 []) = true := by decide +kernel
#time
theorem c92 : scanMaxList 11 ps19 1536 3 (3*92) (hi19c.getD 92 []) = true := by decide +kernel
#time
theorem c93 : scanMaxList 11 ps19 1536 3 (3*93) (hi19c.getD 93 []) = true := by decide +kernel
#time
theorem c94 : scanMaxList 11 ps19 1536 3 (3*94) (hi19c.getD 94 []) = true := by decide +kernel
#time
theorem c95 : scanMaxList 11 ps19 1536 3 (3*95) (hi19c.getD 95 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 64 ≤ k) (h2 : k < 96) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P2
