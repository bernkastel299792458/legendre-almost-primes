import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 1344..1439. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P14
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c448 : scanMaxList 11 ps19 1536 3 (3*448) (hi19c.getD 448 []) = true := by decide +kernel
#time
theorem c449 : scanMaxList 11 ps19 1536 3 (3*449) (hi19c.getD 449 []) = true := by decide +kernel
#time
theorem c450 : scanMaxList 11 ps19 1536 3 (3*450) (hi19c.getD 450 []) = true := by decide +kernel
#time
theorem c451 : scanMaxList 11 ps19 1536 3 (3*451) (hi19c.getD 451 []) = true := by decide +kernel
#time
theorem c452 : scanMaxList 11 ps19 1536 3 (3*452) (hi19c.getD 452 []) = true := by decide +kernel
#time
theorem c453 : scanMaxList 11 ps19 1536 3 (3*453) (hi19c.getD 453 []) = true := by decide +kernel
#time
theorem c454 : scanMaxList 11 ps19 1536 3 (3*454) (hi19c.getD 454 []) = true := by decide +kernel
#time
theorem c455 : scanMaxList 11 ps19 1536 3 (3*455) (hi19c.getD 455 []) = true := by decide +kernel
#time
theorem c456 : scanMaxList 11 ps19 1536 3 (3*456) (hi19c.getD 456 []) = true := by decide +kernel
#time
theorem c457 : scanMaxList 11 ps19 1536 3 (3*457) (hi19c.getD 457 []) = true := by decide +kernel
#time
theorem c458 : scanMaxList 11 ps19 1536 3 (3*458) (hi19c.getD 458 []) = true := by decide +kernel
#time
theorem c459 : scanMaxList 11 ps19 1536 3 (3*459) (hi19c.getD 459 []) = true := by decide +kernel
#time
theorem c460 : scanMaxList 11 ps19 1536 3 (3*460) (hi19c.getD 460 []) = true := by decide +kernel
#time
theorem c461 : scanMaxList 11 ps19 1536 3 (3*461) (hi19c.getD 461 []) = true := by decide +kernel
#time
theorem c462 : scanMaxList 11 ps19 1536 3 (3*462) (hi19c.getD 462 []) = true := by decide +kernel
#time
theorem c463 : scanMaxList 11 ps19 1536 3 (3*463) (hi19c.getD 463 []) = true := by decide +kernel
#time
theorem c464 : scanMaxList 11 ps19 1536 3 (3*464) (hi19c.getD 464 []) = true := by decide +kernel
#time
theorem c465 : scanMaxList 11 ps19 1536 3 (3*465) (hi19c.getD 465 []) = true := by decide +kernel
#time
theorem c466 : scanMaxList 11 ps19 1536 3 (3*466) (hi19c.getD 466 []) = true := by decide +kernel
#time
theorem c467 : scanMaxList 11 ps19 1536 3 (3*467) (hi19c.getD 467 []) = true := by decide +kernel
#time
theorem c468 : scanMaxList 11 ps19 1536 3 (3*468) (hi19c.getD 468 []) = true := by decide +kernel
#time
theorem c469 : scanMaxList 11 ps19 1536 3 (3*469) (hi19c.getD 469 []) = true := by decide +kernel
#time
theorem c470 : scanMaxList 11 ps19 1536 3 (3*470) (hi19c.getD 470 []) = true := by decide +kernel
#time
theorem c471 : scanMaxList 11 ps19 1536 3 (3*471) (hi19c.getD 471 []) = true := by decide +kernel
#time
theorem c472 : scanMaxList 11 ps19 1536 3 (3*472) (hi19c.getD 472 []) = true := by decide +kernel
#time
theorem c473 : scanMaxList 11 ps19 1536 3 (3*473) (hi19c.getD 473 []) = true := by decide +kernel
#time
theorem c474 : scanMaxList 11 ps19 1536 3 (3*474) (hi19c.getD 474 []) = true := by decide +kernel
#time
theorem c475 : scanMaxList 11 ps19 1536 3 (3*475) (hi19c.getD 475 []) = true := by decide +kernel
#time
theorem c476 : scanMaxList 11 ps19 1536 3 (3*476) (hi19c.getD 476 []) = true := by decide +kernel
#time
theorem c477 : scanMaxList 11 ps19 1536 3 (3*477) (hi19c.getD 477 []) = true := by decide +kernel
#time
theorem c478 : scanMaxList 11 ps19 1536 3 (3*478) (hi19c.getD 478 []) = true := by decide +kernel
#time
theorem c479 : scanMaxList 11 ps19 1536 3 (3*479) (hi19c.getD 479 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 448 ≤ k) (h2 : k < 480) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c448, c449, c450, c451, c452, c453, c454, c455, c456, c457, c458, c459, c460, c461, c462, c463, c464, c465, c466, c467, c468, c469, c470, c471, c472, c473, c474, c475, c476, c477, c478, c479]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P14
