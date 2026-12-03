import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 960..1055. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P10
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c320 : scanMaxList 11 ps19 1536 3 (3*320) (hi19c.getD 320 []) = true := by decide +kernel
#time
theorem c321 : scanMaxList 11 ps19 1536 3 (3*321) (hi19c.getD 321 []) = true := by decide +kernel
#time
theorem c322 : scanMaxList 11 ps19 1536 3 (3*322) (hi19c.getD 322 []) = true := by decide +kernel
#time
theorem c323 : scanMaxList 11 ps19 1536 3 (3*323) (hi19c.getD 323 []) = true := by decide +kernel
#time
theorem c324 : scanMaxList 11 ps19 1536 3 (3*324) (hi19c.getD 324 []) = true := by decide +kernel
#time
theorem c325 : scanMaxList 11 ps19 1536 3 (3*325) (hi19c.getD 325 []) = true := by decide +kernel
#time
theorem c326 : scanMaxList 11 ps19 1536 3 (3*326) (hi19c.getD 326 []) = true := by decide +kernel
#time
theorem c327 : scanMaxList 11 ps19 1536 3 (3*327) (hi19c.getD 327 []) = true := by decide +kernel
#time
theorem c328 : scanMaxList 11 ps19 1536 3 (3*328) (hi19c.getD 328 []) = true := by decide +kernel
#time
theorem c329 : scanMaxList 11 ps19 1536 3 (3*329) (hi19c.getD 329 []) = true := by decide +kernel
#time
theorem c330 : scanMaxList 11 ps19 1536 3 (3*330) (hi19c.getD 330 []) = true := by decide +kernel
#time
theorem c331 : scanMaxList 11 ps19 1536 3 (3*331) (hi19c.getD 331 []) = true := by decide +kernel
#time
theorem c332 : scanMaxList 11 ps19 1536 3 (3*332) (hi19c.getD 332 []) = true := by decide +kernel
#time
theorem c333 : scanMaxList 11 ps19 1536 3 (3*333) (hi19c.getD 333 []) = true := by decide +kernel
#time
theorem c334 : scanMaxList 11 ps19 1536 3 (3*334) (hi19c.getD 334 []) = true := by decide +kernel
#time
theorem c335 : scanMaxList 11 ps19 1536 3 (3*335) (hi19c.getD 335 []) = true := by decide +kernel
#time
theorem c336 : scanMaxList 11 ps19 1536 3 (3*336) (hi19c.getD 336 []) = true := by decide +kernel
#time
theorem c337 : scanMaxList 11 ps19 1536 3 (3*337) (hi19c.getD 337 []) = true := by decide +kernel
#time
theorem c338 : scanMaxList 11 ps19 1536 3 (3*338) (hi19c.getD 338 []) = true := by decide +kernel
#time
theorem c339 : scanMaxList 11 ps19 1536 3 (3*339) (hi19c.getD 339 []) = true := by decide +kernel
#time
theorem c340 : scanMaxList 11 ps19 1536 3 (3*340) (hi19c.getD 340 []) = true := by decide +kernel
#time
theorem c341 : scanMaxList 11 ps19 1536 3 (3*341) (hi19c.getD 341 []) = true := by decide +kernel
#time
theorem c342 : scanMaxList 11 ps19 1536 3 (3*342) (hi19c.getD 342 []) = true := by decide +kernel
#time
theorem c343 : scanMaxList 11 ps19 1536 3 (3*343) (hi19c.getD 343 []) = true := by decide +kernel
#time
theorem c344 : scanMaxList 11 ps19 1536 3 (3*344) (hi19c.getD 344 []) = true := by decide +kernel
#time
theorem c345 : scanMaxList 11 ps19 1536 3 (3*345) (hi19c.getD 345 []) = true := by decide +kernel
#time
theorem c346 : scanMaxList 11 ps19 1536 3 (3*346) (hi19c.getD 346 []) = true := by decide +kernel
#time
theorem c347 : scanMaxList 11 ps19 1536 3 (3*347) (hi19c.getD 347 []) = true := by decide +kernel
#time
theorem c348 : scanMaxList 11 ps19 1536 3 (3*348) (hi19c.getD 348 []) = true := by decide +kernel
#time
theorem c349 : scanMaxList 11 ps19 1536 3 (3*349) (hi19c.getD 349 []) = true := by decide +kernel
#time
theorem c350 : scanMaxList 11 ps19 1536 3 (3*350) (hi19c.getD 350 []) = true := by decide +kernel
#time
theorem c351 : scanMaxList 11 ps19 1536 3 (3*351) (hi19c.getD 351 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 320 ≤ k) (h2 : k < 352) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c320, c321, c322, c323, c324, c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335, c336, c337, c338, c339, c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P10
