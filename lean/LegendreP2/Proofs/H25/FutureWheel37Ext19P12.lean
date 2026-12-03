import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 1152..1247. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P12
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c384 : scanMaxList 11 ps19 1536 3 (3*384) (hi19c.getD 384 []) = true := by decide +kernel
#time
theorem c385 : scanMaxList 11 ps19 1536 3 (3*385) (hi19c.getD 385 []) = true := by decide +kernel
#time
theorem c386 : scanMaxList 11 ps19 1536 3 (3*386) (hi19c.getD 386 []) = true := by decide +kernel
#time
theorem c387 : scanMaxList 11 ps19 1536 3 (3*387) (hi19c.getD 387 []) = true := by decide +kernel
#time
theorem c388 : scanMaxList 11 ps19 1536 3 (3*388) (hi19c.getD 388 []) = true := by decide +kernel
#time
theorem c389 : scanMaxList 11 ps19 1536 3 (3*389) (hi19c.getD 389 []) = true := by decide +kernel
#time
theorem c390 : scanMaxList 11 ps19 1536 3 (3*390) (hi19c.getD 390 []) = true := by decide +kernel
#time
theorem c391 : scanMaxList 11 ps19 1536 3 (3*391) (hi19c.getD 391 []) = true := by decide +kernel
#time
theorem c392 : scanMaxList 11 ps19 1536 3 (3*392) (hi19c.getD 392 []) = true := by decide +kernel
#time
theorem c393 : scanMaxList 11 ps19 1536 3 (3*393) (hi19c.getD 393 []) = true := by decide +kernel
#time
theorem c394 : scanMaxList 11 ps19 1536 3 (3*394) (hi19c.getD 394 []) = true := by decide +kernel
#time
theorem c395 : scanMaxList 11 ps19 1536 3 (3*395) (hi19c.getD 395 []) = true := by decide +kernel
#time
theorem c396 : scanMaxList 11 ps19 1536 3 (3*396) (hi19c.getD 396 []) = true := by decide +kernel
#time
theorem c397 : scanMaxList 11 ps19 1536 3 (3*397) (hi19c.getD 397 []) = true := by decide +kernel
#time
theorem c398 : scanMaxList 11 ps19 1536 3 (3*398) (hi19c.getD 398 []) = true := by decide +kernel
#time
theorem c399 : scanMaxList 11 ps19 1536 3 (3*399) (hi19c.getD 399 []) = true := by decide +kernel
#time
theorem c400 : scanMaxList 11 ps19 1536 3 (3*400) (hi19c.getD 400 []) = true := by decide +kernel
#time
theorem c401 : scanMaxList 11 ps19 1536 3 (3*401) (hi19c.getD 401 []) = true := by decide +kernel
#time
theorem c402 : scanMaxList 11 ps19 1536 3 (3*402) (hi19c.getD 402 []) = true := by decide +kernel
#time
theorem c403 : scanMaxList 11 ps19 1536 3 (3*403) (hi19c.getD 403 []) = true := by decide +kernel
#time
theorem c404 : scanMaxList 11 ps19 1536 3 (3*404) (hi19c.getD 404 []) = true := by decide +kernel
#time
theorem c405 : scanMaxList 11 ps19 1536 3 (3*405) (hi19c.getD 405 []) = true := by decide +kernel
#time
theorem c406 : scanMaxList 11 ps19 1536 3 (3*406) (hi19c.getD 406 []) = true := by decide +kernel
#time
theorem c407 : scanMaxList 11 ps19 1536 3 (3*407) (hi19c.getD 407 []) = true := by decide +kernel
#time
theorem c408 : scanMaxList 11 ps19 1536 3 (3*408) (hi19c.getD 408 []) = true := by decide +kernel
#time
theorem c409 : scanMaxList 11 ps19 1536 3 (3*409) (hi19c.getD 409 []) = true := by decide +kernel
#time
theorem c410 : scanMaxList 11 ps19 1536 3 (3*410) (hi19c.getD 410 []) = true := by decide +kernel
#time
theorem c411 : scanMaxList 11 ps19 1536 3 (3*411) (hi19c.getD 411 []) = true := by decide +kernel
#time
theorem c412 : scanMaxList 11 ps19 1536 3 (3*412) (hi19c.getD 412 []) = true := by decide +kernel
#time
theorem c413 : scanMaxList 11 ps19 1536 3 (3*413) (hi19c.getD 413 []) = true := by decide +kernel
#time
theorem c414 : scanMaxList 11 ps19 1536 3 (3*414) (hi19c.getD 414 []) = true := by decide +kernel
#time
theorem c415 : scanMaxList 11 ps19 1536 3 (3*415) (hi19c.getD 415 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 384 ≤ k) (h2 : k < 416) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c384, c385, c386, c387, c388, c389, c390, c391, c392, c393, c394, c395, c396, c397, c398, c399, c400, c401, c402, c403, c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P12
