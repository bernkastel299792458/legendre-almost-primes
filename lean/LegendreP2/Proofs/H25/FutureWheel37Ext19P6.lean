import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 576..671. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P6
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c192 : scanMaxList 11 ps19 1536 3 (3*192) (hi19c.getD 192 []) = true := by decide +kernel
#time
theorem c193 : scanMaxList 11 ps19 1536 3 (3*193) (hi19c.getD 193 []) = true := by decide +kernel
#time
theorem c194 : scanMaxList 11 ps19 1536 3 (3*194) (hi19c.getD 194 []) = true := by decide +kernel
#time
theorem c195 : scanMaxList 11 ps19 1536 3 (3*195) (hi19c.getD 195 []) = true := by decide +kernel
#time
theorem c196 : scanMaxList 11 ps19 1536 3 (3*196) (hi19c.getD 196 []) = true := by decide +kernel
#time
theorem c197 : scanMaxList 11 ps19 1536 3 (3*197) (hi19c.getD 197 []) = true := by decide +kernel
#time
theorem c198 : scanMaxList 11 ps19 1536 3 (3*198) (hi19c.getD 198 []) = true := by decide +kernel
#time
theorem c199 : scanMaxList 11 ps19 1536 3 (3*199) (hi19c.getD 199 []) = true := by decide +kernel
#time
theorem c200 : scanMaxList 11 ps19 1536 3 (3*200) (hi19c.getD 200 []) = true := by decide +kernel
#time
theorem c201 : scanMaxList 11 ps19 1536 3 (3*201) (hi19c.getD 201 []) = true := by decide +kernel
#time
theorem c202 : scanMaxList 11 ps19 1536 3 (3*202) (hi19c.getD 202 []) = true := by decide +kernel
#time
theorem c203 : scanMaxList 11 ps19 1536 3 (3*203) (hi19c.getD 203 []) = true := by decide +kernel
#time
theorem c204 : scanMaxList 11 ps19 1536 3 (3*204) (hi19c.getD 204 []) = true := by decide +kernel
#time
theorem c205 : scanMaxList 11 ps19 1536 3 (3*205) (hi19c.getD 205 []) = true := by decide +kernel
#time
theorem c206 : scanMaxList 11 ps19 1536 3 (3*206) (hi19c.getD 206 []) = true := by decide +kernel
#time
theorem c207 : scanMaxList 11 ps19 1536 3 (3*207) (hi19c.getD 207 []) = true := by decide +kernel
#time
theorem c208 : scanMaxList 11 ps19 1536 3 (3*208) (hi19c.getD 208 []) = true := by decide +kernel
#time
theorem c209 : scanMaxList 11 ps19 1536 3 (3*209) (hi19c.getD 209 []) = true := by decide +kernel
#time
theorem c210 : scanMaxList 11 ps19 1536 3 (3*210) (hi19c.getD 210 []) = true := by decide +kernel
#time
theorem c211 : scanMaxList 11 ps19 1536 3 (3*211) (hi19c.getD 211 []) = true := by decide +kernel
#time
theorem c212 : scanMaxList 11 ps19 1536 3 (3*212) (hi19c.getD 212 []) = true := by decide +kernel
#time
theorem c213 : scanMaxList 11 ps19 1536 3 (3*213) (hi19c.getD 213 []) = true := by decide +kernel
#time
theorem c214 : scanMaxList 11 ps19 1536 3 (3*214) (hi19c.getD 214 []) = true := by decide +kernel
#time
theorem c215 : scanMaxList 11 ps19 1536 3 (3*215) (hi19c.getD 215 []) = true := by decide +kernel
#time
theorem c216 : scanMaxList 11 ps19 1536 3 (3*216) (hi19c.getD 216 []) = true := by decide +kernel
#time
theorem c217 : scanMaxList 11 ps19 1536 3 (3*217) (hi19c.getD 217 []) = true := by decide +kernel
#time
theorem c218 : scanMaxList 11 ps19 1536 3 (3*218) (hi19c.getD 218 []) = true := by decide +kernel
#time
theorem c219 : scanMaxList 11 ps19 1536 3 (3*219) (hi19c.getD 219 []) = true := by decide +kernel
#time
theorem c220 : scanMaxList 11 ps19 1536 3 (3*220) (hi19c.getD 220 []) = true := by decide +kernel
#time
theorem c221 : scanMaxList 11 ps19 1536 3 (3*221) (hi19c.getD 221 []) = true := by decide +kernel
#time
theorem c222 : scanMaxList 11 ps19 1536 3 (3*222) (hi19c.getD 222 []) = true := by decide +kernel
#time
theorem c223 : scanMaxList 11 ps19 1536 3 (3*223) (hi19c.getD 223 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 192 ≤ k) (h2 : k < 224) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207, c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P6
