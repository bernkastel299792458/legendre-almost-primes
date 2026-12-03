import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 672..767. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P7
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c224 : scanMaxList 11 ps19 1536 3 (3*224) (hi19c.getD 224 []) = true := by decide +kernel
#time
theorem c225 : scanMaxList 11 ps19 1536 3 (3*225) (hi19c.getD 225 []) = true := by decide +kernel
#time
theorem c226 : scanMaxList 11 ps19 1536 3 (3*226) (hi19c.getD 226 []) = true := by decide +kernel
#time
theorem c227 : scanMaxList 11 ps19 1536 3 (3*227) (hi19c.getD 227 []) = true := by decide +kernel
#time
theorem c228 : scanMaxList 11 ps19 1536 3 (3*228) (hi19c.getD 228 []) = true := by decide +kernel
#time
theorem c229 : scanMaxList 11 ps19 1536 3 (3*229) (hi19c.getD 229 []) = true := by decide +kernel
#time
theorem c230 : scanMaxList 11 ps19 1536 3 (3*230) (hi19c.getD 230 []) = true := by decide +kernel
#time
theorem c231 : scanMaxList 11 ps19 1536 3 (3*231) (hi19c.getD 231 []) = true := by decide +kernel
#time
theorem c232 : scanMaxList 11 ps19 1536 3 (3*232) (hi19c.getD 232 []) = true := by decide +kernel
#time
theorem c233 : scanMaxList 11 ps19 1536 3 (3*233) (hi19c.getD 233 []) = true := by decide +kernel
#time
theorem c234 : scanMaxList 11 ps19 1536 3 (3*234) (hi19c.getD 234 []) = true := by decide +kernel
#time
theorem c235 : scanMaxList 11 ps19 1536 3 (3*235) (hi19c.getD 235 []) = true := by decide +kernel
#time
theorem c236 : scanMaxList 11 ps19 1536 3 (3*236) (hi19c.getD 236 []) = true := by decide +kernel
#time
theorem c237 : scanMaxList 11 ps19 1536 3 (3*237) (hi19c.getD 237 []) = true := by decide +kernel
#time
theorem c238 : scanMaxList 11 ps19 1536 3 (3*238) (hi19c.getD 238 []) = true := by decide +kernel
#time
theorem c239 : scanMaxList 11 ps19 1536 3 (3*239) (hi19c.getD 239 []) = true := by decide +kernel
#time
theorem c240 : scanMaxList 11 ps19 1536 3 (3*240) (hi19c.getD 240 []) = true := by decide +kernel
#time
theorem c241 : scanMaxList 11 ps19 1536 3 (3*241) (hi19c.getD 241 []) = true := by decide +kernel
#time
theorem c242 : scanMaxList 11 ps19 1536 3 (3*242) (hi19c.getD 242 []) = true := by decide +kernel
#time
theorem c243 : scanMaxList 11 ps19 1536 3 (3*243) (hi19c.getD 243 []) = true := by decide +kernel
#time
theorem c244 : scanMaxList 11 ps19 1536 3 (3*244) (hi19c.getD 244 []) = true := by decide +kernel
#time
theorem c245 : scanMaxList 11 ps19 1536 3 (3*245) (hi19c.getD 245 []) = true := by decide +kernel
#time
theorem c246 : scanMaxList 11 ps19 1536 3 (3*246) (hi19c.getD 246 []) = true := by decide +kernel
#time
theorem c247 : scanMaxList 11 ps19 1536 3 (3*247) (hi19c.getD 247 []) = true := by decide +kernel
#time
theorem c248 : scanMaxList 11 ps19 1536 3 (3*248) (hi19c.getD 248 []) = true := by decide +kernel
#time
theorem c249 : scanMaxList 11 ps19 1536 3 (3*249) (hi19c.getD 249 []) = true := by decide +kernel
#time
theorem c250 : scanMaxList 11 ps19 1536 3 (3*250) (hi19c.getD 250 []) = true := by decide +kernel
#time
theorem c251 : scanMaxList 11 ps19 1536 3 (3*251) (hi19c.getD 251 []) = true := by decide +kernel
#time
theorem c252 : scanMaxList 11 ps19 1536 3 (3*252) (hi19c.getD 252 []) = true := by decide +kernel
#time
theorem c253 : scanMaxList 11 ps19 1536 3 (3*253) (hi19c.getD 253 []) = true := by decide +kernel
#time
theorem c254 : scanMaxList 11 ps19 1536 3 (3*254) (hi19c.getD 254 []) = true := by decide +kernel
#time
theorem c255 : scanMaxList 11 ps19 1536 3 (3*255) (hi19c.getD 255 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 224 ≤ k) (h2 : k < 256) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239, c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P7
