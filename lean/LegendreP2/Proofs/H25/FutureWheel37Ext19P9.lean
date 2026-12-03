import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 864..959. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P9
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c288 : scanMaxList 11 ps19 1536 3 (3*288) (hi19c.getD 288 []) = true := by decide +kernel
#time
theorem c289 : scanMaxList 11 ps19 1536 3 (3*289) (hi19c.getD 289 []) = true := by decide +kernel
#time
theorem c290 : scanMaxList 11 ps19 1536 3 (3*290) (hi19c.getD 290 []) = true := by decide +kernel
#time
theorem c291 : scanMaxList 11 ps19 1536 3 (3*291) (hi19c.getD 291 []) = true := by decide +kernel
#time
theorem c292 : scanMaxList 11 ps19 1536 3 (3*292) (hi19c.getD 292 []) = true := by decide +kernel
#time
theorem c293 : scanMaxList 11 ps19 1536 3 (3*293) (hi19c.getD 293 []) = true := by decide +kernel
#time
theorem c294 : scanMaxList 11 ps19 1536 3 (3*294) (hi19c.getD 294 []) = true := by decide +kernel
#time
theorem c295 : scanMaxList 11 ps19 1536 3 (3*295) (hi19c.getD 295 []) = true := by decide +kernel
#time
theorem c296 : scanMaxList 11 ps19 1536 3 (3*296) (hi19c.getD 296 []) = true := by decide +kernel
#time
theorem c297 : scanMaxList 11 ps19 1536 3 (3*297) (hi19c.getD 297 []) = true := by decide +kernel
#time
theorem c298 : scanMaxList 11 ps19 1536 3 (3*298) (hi19c.getD 298 []) = true := by decide +kernel
#time
theorem c299 : scanMaxList 11 ps19 1536 3 (3*299) (hi19c.getD 299 []) = true := by decide +kernel
#time
theorem c300 : scanMaxList 11 ps19 1536 3 (3*300) (hi19c.getD 300 []) = true := by decide +kernel
#time
theorem c301 : scanMaxList 11 ps19 1536 3 (3*301) (hi19c.getD 301 []) = true := by decide +kernel
#time
theorem c302 : scanMaxList 11 ps19 1536 3 (3*302) (hi19c.getD 302 []) = true := by decide +kernel
#time
theorem c303 : scanMaxList 11 ps19 1536 3 (3*303) (hi19c.getD 303 []) = true := by decide +kernel
#time
theorem c304 : scanMaxList 11 ps19 1536 3 (3*304) (hi19c.getD 304 []) = true := by decide +kernel
#time
theorem c305 : scanMaxList 11 ps19 1536 3 (3*305) (hi19c.getD 305 []) = true := by decide +kernel
#time
theorem c306 : scanMaxList 11 ps19 1536 3 (3*306) (hi19c.getD 306 []) = true := by decide +kernel
#time
theorem c307 : scanMaxList 11 ps19 1536 3 (3*307) (hi19c.getD 307 []) = true := by decide +kernel
#time
theorem c308 : scanMaxList 11 ps19 1536 3 (3*308) (hi19c.getD 308 []) = true := by decide +kernel
#time
theorem c309 : scanMaxList 11 ps19 1536 3 (3*309) (hi19c.getD 309 []) = true := by decide +kernel
#time
theorem c310 : scanMaxList 11 ps19 1536 3 (3*310) (hi19c.getD 310 []) = true := by decide +kernel
#time
theorem c311 : scanMaxList 11 ps19 1536 3 (3*311) (hi19c.getD 311 []) = true := by decide +kernel
#time
theorem c312 : scanMaxList 11 ps19 1536 3 (3*312) (hi19c.getD 312 []) = true := by decide +kernel
#time
theorem c313 : scanMaxList 11 ps19 1536 3 (3*313) (hi19c.getD 313 []) = true := by decide +kernel
#time
theorem c314 : scanMaxList 11 ps19 1536 3 (3*314) (hi19c.getD 314 []) = true := by decide +kernel
#time
theorem c315 : scanMaxList 11 ps19 1536 3 (3*315) (hi19c.getD 315 []) = true := by decide +kernel
#time
theorem c316 : scanMaxList 11 ps19 1536 3 (3*316) (hi19c.getD 316 []) = true := by decide +kernel
#time
theorem c317 : scanMaxList 11 ps19 1536 3 (3*317) (hi19c.getD 317 []) = true := by decide +kernel
#time
theorem c318 : scanMaxList 11 ps19 1536 3 (3*318) (hi19c.getD 318 []) = true := by decide +kernel
#time
theorem c319 : scanMaxList 11 ps19 1536 3 (3*319) (hi19c.getD 319 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 288 ≤ k) (h2 : k < 320) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303, c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P9
