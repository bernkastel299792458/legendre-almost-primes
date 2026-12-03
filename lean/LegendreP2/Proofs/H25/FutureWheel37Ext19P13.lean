import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 1248..1343. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P13
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c416 : scanMaxList 11 ps19 1536 3 (3*416) (hi19c.getD 416 []) = true := by decide +kernel
#time
theorem c417 : scanMaxList 11 ps19 1536 3 (3*417) (hi19c.getD 417 []) = true := by decide +kernel
#time
theorem c418 : scanMaxList 11 ps19 1536 3 (3*418) (hi19c.getD 418 []) = true := by decide +kernel
#time
theorem c419 : scanMaxList 11 ps19 1536 3 (3*419) (hi19c.getD 419 []) = true := by decide +kernel
#time
theorem c420 : scanMaxList 11 ps19 1536 3 (3*420) (hi19c.getD 420 []) = true := by decide +kernel
#time
theorem c421 : scanMaxList 11 ps19 1536 3 (3*421) (hi19c.getD 421 []) = true := by decide +kernel
#time
theorem c422 : scanMaxList 11 ps19 1536 3 (3*422) (hi19c.getD 422 []) = true := by decide +kernel
#time
theorem c423 : scanMaxList 11 ps19 1536 3 (3*423) (hi19c.getD 423 []) = true := by decide +kernel
#time
theorem c424 : scanMaxList 11 ps19 1536 3 (3*424) (hi19c.getD 424 []) = true := by decide +kernel
#time
theorem c425 : scanMaxList 11 ps19 1536 3 (3*425) (hi19c.getD 425 []) = true := by decide +kernel
#time
theorem c426 : scanMaxList 11 ps19 1536 3 (3*426) (hi19c.getD 426 []) = true := by decide +kernel
#time
theorem c427 : scanMaxList 11 ps19 1536 3 (3*427) (hi19c.getD 427 []) = true := by decide +kernel
#time
theorem c428 : scanMaxList 11 ps19 1536 3 (3*428) (hi19c.getD 428 []) = true := by decide +kernel
#time
theorem c429 : scanMaxList 11 ps19 1536 3 (3*429) (hi19c.getD 429 []) = true := by decide +kernel
#time
theorem c430 : scanMaxList 11 ps19 1536 3 (3*430) (hi19c.getD 430 []) = true := by decide +kernel
#time
theorem c431 : scanMaxList 11 ps19 1536 3 (3*431) (hi19c.getD 431 []) = true := by decide +kernel
#time
theorem c432 : scanMaxList 11 ps19 1536 3 (3*432) (hi19c.getD 432 []) = true := by decide +kernel
#time
theorem c433 : scanMaxList 11 ps19 1536 3 (3*433) (hi19c.getD 433 []) = true := by decide +kernel
#time
theorem c434 : scanMaxList 11 ps19 1536 3 (3*434) (hi19c.getD 434 []) = true := by decide +kernel
#time
theorem c435 : scanMaxList 11 ps19 1536 3 (3*435) (hi19c.getD 435 []) = true := by decide +kernel
#time
theorem c436 : scanMaxList 11 ps19 1536 3 (3*436) (hi19c.getD 436 []) = true := by decide +kernel
#time
theorem c437 : scanMaxList 11 ps19 1536 3 (3*437) (hi19c.getD 437 []) = true := by decide +kernel
#time
theorem c438 : scanMaxList 11 ps19 1536 3 (3*438) (hi19c.getD 438 []) = true := by decide +kernel
#time
theorem c439 : scanMaxList 11 ps19 1536 3 (3*439) (hi19c.getD 439 []) = true := by decide +kernel
#time
theorem c440 : scanMaxList 11 ps19 1536 3 (3*440) (hi19c.getD 440 []) = true := by decide +kernel
#time
theorem c441 : scanMaxList 11 ps19 1536 3 (3*441) (hi19c.getD 441 []) = true := by decide +kernel
#time
theorem c442 : scanMaxList 11 ps19 1536 3 (3*442) (hi19c.getD 442 []) = true := by decide +kernel
#time
theorem c443 : scanMaxList 11 ps19 1536 3 (3*443) (hi19c.getD 443 []) = true := by decide +kernel
#time
theorem c444 : scanMaxList 11 ps19 1536 3 (3*444) (hi19c.getD 444 []) = true := by decide +kernel
#time
theorem c445 : scanMaxList 11 ps19 1536 3 (3*445) (hi19c.getD 445 []) = true := by decide +kernel
#time
theorem c446 : scanMaxList 11 ps19 1536 3 (3*446) (hi19c.getD 446 []) = true := by decide +kernel
#time
theorem c447 : scanMaxList 11 ps19 1536 3 (3*447) (hi19c.getD 447 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 416 ≤ k) (h2 : k < 448) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c416, c417, c418, c419, c420, c421, c422, c423, c424, c425, c426, c427, c428, c429, c430, c431, c432, c433, c434, c435, c436, c437, c438, c439, c440, c441, c442, c443, c444, c445, c446, c447]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P13
