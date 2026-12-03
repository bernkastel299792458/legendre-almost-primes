import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 1056..1151. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P11
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c352 : scanMaxList 11 ps19 1536 3 (3*352) (hi19c.getD 352 []) = true := by decide +kernel
#time
theorem c353 : scanMaxList 11 ps19 1536 3 (3*353) (hi19c.getD 353 []) = true := by decide +kernel
#time
theorem c354 : scanMaxList 11 ps19 1536 3 (3*354) (hi19c.getD 354 []) = true := by decide +kernel
#time
theorem c355 : scanMaxList 11 ps19 1536 3 (3*355) (hi19c.getD 355 []) = true := by decide +kernel
#time
theorem c356 : scanMaxList 11 ps19 1536 3 (3*356) (hi19c.getD 356 []) = true := by decide +kernel
#time
theorem c357 : scanMaxList 11 ps19 1536 3 (3*357) (hi19c.getD 357 []) = true := by decide +kernel
#time
theorem c358 : scanMaxList 11 ps19 1536 3 (3*358) (hi19c.getD 358 []) = true := by decide +kernel
#time
theorem c359 : scanMaxList 11 ps19 1536 3 (3*359) (hi19c.getD 359 []) = true := by decide +kernel
#time
theorem c360 : scanMaxList 11 ps19 1536 3 (3*360) (hi19c.getD 360 []) = true := by decide +kernel
#time
theorem c361 : scanMaxList 11 ps19 1536 3 (3*361) (hi19c.getD 361 []) = true := by decide +kernel
#time
theorem c362 : scanMaxList 11 ps19 1536 3 (3*362) (hi19c.getD 362 []) = true := by decide +kernel
#time
theorem c363 : scanMaxList 11 ps19 1536 3 (3*363) (hi19c.getD 363 []) = true := by decide +kernel
#time
theorem c364 : scanMaxList 11 ps19 1536 3 (3*364) (hi19c.getD 364 []) = true := by decide +kernel
#time
theorem c365 : scanMaxList 11 ps19 1536 3 (3*365) (hi19c.getD 365 []) = true := by decide +kernel
#time
theorem c366 : scanMaxList 11 ps19 1536 3 (3*366) (hi19c.getD 366 []) = true := by decide +kernel
#time
theorem c367 : scanMaxList 11 ps19 1536 3 (3*367) (hi19c.getD 367 []) = true := by decide +kernel
#time
theorem c368 : scanMaxList 11 ps19 1536 3 (3*368) (hi19c.getD 368 []) = true := by decide +kernel
#time
theorem c369 : scanMaxList 11 ps19 1536 3 (3*369) (hi19c.getD 369 []) = true := by decide +kernel
#time
theorem c370 : scanMaxList 11 ps19 1536 3 (3*370) (hi19c.getD 370 []) = true := by decide +kernel
#time
theorem c371 : scanMaxList 11 ps19 1536 3 (3*371) (hi19c.getD 371 []) = true := by decide +kernel
#time
theorem c372 : scanMaxList 11 ps19 1536 3 (3*372) (hi19c.getD 372 []) = true := by decide +kernel
#time
theorem c373 : scanMaxList 11 ps19 1536 3 (3*373) (hi19c.getD 373 []) = true := by decide +kernel
#time
theorem c374 : scanMaxList 11 ps19 1536 3 (3*374) (hi19c.getD 374 []) = true := by decide +kernel
#time
theorem c375 : scanMaxList 11 ps19 1536 3 (3*375) (hi19c.getD 375 []) = true := by decide +kernel
#time
theorem c376 : scanMaxList 11 ps19 1536 3 (3*376) (hi19c.getD 376 []) = true := by decide +kernel
#time
theorem c377 : scanMaxList 11 ps19 1536 3 (3*377) (hi19c.getD 377 []) = true := by decide +kernel
#time
theorem c378 : scanMaxList 11 ps19 1536 3 (3*378) (hi19c.getD 378 []) = true := by decide +kernel
#time
theorem c379 : scanMaxList 11 ps19 1536 3 (3*379) (hi19c.getD 379 []) = true := by decide +kernel
#time
theorem c380 : scanMaxList 11 ps19 1536 3 (3*380) (hi19c.getD 380 []) = true := by decide +kernel
#time
theorem c381 : scanMaxList 11 ps19 1536 3 (3*381) (hi19c.getD 381 []) = true := by decide +kernel
#time
theorem c382 : scanMaxList 11 ps19 1536 3 (3*382) (hi19c.getD 382 []) = true := by decide +kernel
#time
theorem c383 : scanMaxList 11 ps19 1536 3 (3*383) (hi19c.getD 383 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 352 ≤ k) (h2 : k < 384) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c352, c353, c354, c355, c356, c357, c358, c359, c360, c361, c362, c363, c364, c365, c366, c367, c368, c369, c370, c371, c372, c373, c374, c375, c376, c377, c378, c379, c380, c381, c382, c383]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P11
