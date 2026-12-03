import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 1440..1535. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P15
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c480 : scanMaxList 11 ps19 1536 3 (3*480) (hi19c.getD 480 []) = true := by decide +kernel
#time
theorem c481 : scanMaxList 11 ps19 1536 3 (3*481) (hi19c.getD 481 []) = true := by decide +kernel
#time
theorem c482 : scanMaxList 11 ps19 1536 3 (3*482) (hi19c.getD 482 []) = true := by decide +kernel
#time
theorem c483 : scanMaxList 11 ps19 1536 3 (3*483) (hi19c.getD 483 []) = true := by decide +kernel
#time
theorem c484 : scanMaxList 11 ps19 1536 3 (3*484) (hi19c.getD 484 []) = true := by decide +kernel
#time
theorem c485 : scanMaxList 11 ps19 1536 3 (3*485) (hi19c.getD 485 []) = true := by decide +kernel
#time
theorem c486 : scanMaxList 11 ps19 1536 3 (3*486) (hi19c.getD 486 []) = true := by decide +kernel
#time
theorem c487 : scanMaxList 11 ps19 1536 3 (3*487) (hi19c.getD 487 []) = true := by decide +kernel
#time
theorem c488 : scanMaxList 11 ps19 1536 3 (3*488) (hi19c.getD 488 []) = true := by decide +kernel
#time
theorem c489 : scanMaxList 11 ps19 1536 3 (3*489) (hi19c.getD 489 []) = true := by decide +kernel
#time
theorem c490 : scanMaxList 11 ps19 1536 3 (3*490) (hi19c.getD 490 []) = true := by decide +kernel
#time
theorem c491 : scanMaxList 11 ps19 1536 3 (3*491) (hi19c.getD 491 []) = true := by decide +kernel
#time
theorem c492 : scanMaxList 11 ps19 1536 3 (3*492) (hi19c.getD 492 []) = true := by decide +kernel
#time
theorem c493 : scanMaxList 11 ps19 1536 3 (3*493) (hi19c.getD 493 []) = true := by decide +kernel
#time
theorem c494 : scanMaxList 11 ps19 1536 3 (3*494) (hi19c.getD 494 []) = true := by decide +kernel
#time
theorem c495 : scanMaxList 11 ps19 1536 3 (3*495) (hi19c.getD 495 []) = true := by decide +kernel
#time
theorem c496 : scanMaxList 11 ps19 1536 3 (3*496) (hi19c.getD 496 []) = true := by decide +kernel
#time
theorem c497 : scanMaxList 11 ps19 1536 3 (3*497) (hi19c.getD 497 []) = true := by decide +kernel
#time
theorem c498 : scanMaxList 11 ps19 1536 3 (3*498) (hi19c.getD 498 []) = true := by decide +kernel
#time
theorem c499 : scanMaxList 11 ps19 1536 3 (3*499) (hi19c.getD 499 []) = true := by decide +kernel
#time
theorem c500 : scanMaxList 11 ps19 1536 3 (3*500) (hi19c.getD 500 []) = true := by decide +kernel
#time
theorem c501 : scanMaxList 11 ps19 1536 3 (3*501) (hi19c.getD 501 []) = true := by decide +kernel
#time
theorem c502 : scanMaxList 11 ps19 1536 3 (3*502) (hi19c.getD 502 []) = true := by decide +kernel
#time
theorem c503 : scanMaxList 11 ps19 1536 3 (3*503) (hi19c.getD 503 []) = true := by decide +kernel
#time
theorem c504 : scanMaxList 11 ps19 1536 3 (3*504) (hi19c.getD 504 []) = true := by decide +kernel
#time
theorem c505 : scanMaxList 11 ps19 1536 3 (3*505) (hi19c.getD 505 []) = true := by decide +kernel
#time
theorem c506 : scanMaxList 11 ps19 1536 3 (3*506) (hi19c.getD 506 []) = true := by decide +kernel
#time
theorem c507 : scanMaxList 11 ps19 1536 3 (3*507) (hi19c.getD 507 []) = true := by decide +kernel
#time
theorem c508 : scanMaxList 11 ps19 1536 3 (3*508) (hi19c.getD 508 []) = true := by decide +kernel
#time
theorem c509 : scanMaxList 11 ps19 1536 3 (3*509) (hi19c.getD 509 []) = true := by decide +kernel
#time
theorem c510 : scanMaxList 11 ps19 1536 3 (3*510) (hi19c.getD 510 []) = true := by decide +kernel
#time
theorem c511 : scanMaxList 11 ps19 1536 3 (3*511) (hi19c.getD 511 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 480 ≤ k) (h2 : k < 512) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c480, c481, c482, c483, c484, c485, c486, c487, c488, c489, c490, c491, c492, c493, c494, c495, c496, c497, c498, c499, c500, c501, c502, c503, c504, c505, c506, c507, c508, c509, c510, c511]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P15
