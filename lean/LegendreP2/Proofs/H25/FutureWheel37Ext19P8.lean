import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 768..863. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P8
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c256 : scanMaxList 11 ps19 1536 3 (3*256) (hi19c.getD 256 []) = true := by decide +kernel
#time
theorem c257 : scanMaxList 11 ps19 1536 3 (3*257) (hi19c.getD 257 []) = true := by decide +kernel
#time
theorem c258 : scanMaxList 11 ps19 1536 3 (3*258) (hi19c.getD 258 []) = true := by decide +kernel
#time
theorem c259 : scanMaxList 11 ps19 1536 3 (3*259) (hi19c.getD 259 []) = true := by decide +kernel
#time
theorem c260 : scanMaxList 11 ps19 1536 3 (3*260) (hi19c.getD 260 []) = true := by decide +kernel
#time
theorem c261 : scanMaxList 11 ps19 1536 3 (3*261) (hi19c.getD 261 []) = true := by decide +kernel
#time
theorem c262 : scanMaxList 11 ps19 1536 3 (3*262) (hi19c.getD 262 []) = true := by decide +kernel
#time
theorem c263 : scanMaxList 11 ps19 1536 3 (3*263) (hi19c.getD 263 []) = true := by decide +kernel
#time
theorem c264 : scanMaxList 11 ps19 1536 3 (3*264) (hi19c.getD 264 []) = true := by decide +kernel
#time
theorem c265 : scanMaxList 11 ps19 1536 3 (3*265) (hi19c.getD 265 []) = true := by decide +kernel
#time
theorem c266 : scanMaxList 11 ps19 1536 3 (3*266) (hi19c.getD 266 []) = true := by decide +kernel
#time
theorem c267 : scanMaxList 11 ps19 1536 3 (3*267) (hi19c.getD 267 []) = true := by decide +kernel
#time
theorem c268 : scanMaxList 11 ps19 1536 3 (3*268) (hi19c.getD 268 []) = true := by decide +kernel
#time
theorem c269 : scanMaxList 11 ps19 1536 3 (3*269) (hi19c.getD 269 []) = true := by decide +kernel
#time
theorem c270 : scanMaxList 11 ps19 1536 3 (3*270) (hi19c.getD 270 []) = true := by decide +kernel
#time
theorem c271 : scanMaxList 11 ps19 1536 3 (3*271) (hi19c.getD 271 []) = true := by decide +kernel
#time
theorem c272 : scanMaxList 11 ps19 1536 3 (3*272) (hi19c.getD 272 []) = true := by decide +kernel
#time
theorem c273 : scanMaxList 11 ps19 1536 3 (3*273) (hi19c.getD 273 []) = true := by decide +kernel
#time
theorem c274 : scanMaxList 11 ps19 1536 3 (3*274) (hi19c.getD 274 []) = true := by decide +kernel
#time
theorem c275 : scanMaxList 11 ps19 1536 3 (3*275) (hi19c.getD 275 []) = true := by decide +kernel
#time
theorem c276 : scanMaxList 11 ps19 1536 3 (3*276) (hi19c.getD 276 []) = true := by decide +kernel
#time
theorem c277 : scanMaxList 11 ps19 1536 3 (3*277) (hi19c.getD 277 []) = true := by decide +kernel
#time
theorem c278 : scanMaxList 11 ps19 1536 3 (3*278) (hi19c.getD 278 []) = true := by decide +kernel
#time
theorem c279 : scanMaxList 11 ps19 1536 3 (3*279) (hi19c.getD 279 []) = true := by decide +kernel
#time
theorem c280 : scanMaxList 11 ps19 1536 3 (3*280) (hi19c.getD 280 []) = true := by decide +kernel
#time
theorem c281 : scanMaxList 11 ps19 1536 3 (3*281) (hi19c.getD 281 []) = true := by decide +kernel
#time
theorem c282 : scanMaxList 11 ps19 1536 3 (3*282) (hi19c.getD 282 []) = true := by decide +kernel
#time
theorem c283 : scanMaxList 11 ps19 1536 3 (3*283) (hi19c.getD 283 []) = true := by decide +kernel
#time
theorem c284 : scanMaxList 11 ps19 1536 3 (3*284) (hi19c.getD 284 []) = true := by decide +kernel
#time
theorem c285 : scanMaxList 11 ps19 1536 3 (3*285) (hi19c.getD 285 []) = true := by decide +kernel
#time
theorem c286 : scanMaxList 11 ps19 1536 3 (3*286) (hi19c.getD 286 []) = true := by decide +kernel
#time
theorem c287 : scanMaxList 11 ps19 1536 3 (3*287) (hi19c.getD 287 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 256 ≤ k) (h2 : k < 288) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271, c272, c273, c274, c275, c276, c277, c278, c279, c280, c281, c282, c283, c284, c285, c286, c287]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P8
