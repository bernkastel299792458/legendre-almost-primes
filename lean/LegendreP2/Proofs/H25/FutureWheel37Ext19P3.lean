import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 288..383. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P3
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c96 : scanMaxList 11 ps19 1536 3 (3*96) (hi19c.getD 96 []) = true := by decide +kernel
#time
theorem c97 : scanMaxList 11 ps19 1536 3 (3*97) (hi19c.getD 97 []) = true := by decide +kernel
#time
theorem c98 : scanMaxList 11 ps19 1536 3 (3*98) (hi19c.getD 98 []) = true := by decide +kernel
#time
theorem c99 : scanMaxList 11 ps19 1536 3 (3*99) (hi19c.getD 99 []) = true := by decide +kernel
#time
theorem c100 : scanMaxList 11 ps19 1536 3 (3*100) (hi19c.getD 100 []) = true := by decide +kernel
#time
theorem c101 : scanMaxList 11 ps19 1536 3 (3*101) (hi19c.getD 101 []) = true := by decide +kernel
#time
theorem c102 : scanMaxList 11 ps19 1536 3 (3*102) (hi19c.getD 102 []) = true := by decide +kernel
#time
theorem c103 : scanMaxList 11 ps19 1536 3 (3*103) (hi19c.getD 103 []) = true := by decide +kernel
#time
theorem c104 : scanMaxList 11 ps19 1536 3 (3*104) (hi19c.getD 104 []) = true := by decide +kernel
#time
theorem c105 : scanMaxList 11 ps19 1536 3 (3*105) (hi19c.getD 105 []) = true := by decide +kernel
#time
theorem c106 : scanMaxList 11 ps19 1536 3 (3*106) (hi19c.getD 106 []) = true := by decide +kernel
#time
theorem c107 : scanMaxList 11 ps19 1536 3 (3*107) (hi19c.getD 107 []) = true := by decide +kernel
#time
theorem c108 : scanMaxList 11 ps19 1536 3 (3*108) (hi19c.getD 108 []) = true := by decide +kernel
#time
theorem c109 : scanMaxList 11 ps19 1536 3 (3*109) (hi19c.getD 109 []) = true := by decide +kernel
#time
theorem c110 : scanMaxList 11 ps19 1536 3 (3*110) (hi19c.getD 110 []) = true := by decide +kernel
#time
theorem c111 : scanMaxList 11 ps19 1536 3 (3*111) (hi19c.getD 111 []) = true := by decide +kernel
#time
theorem c112 : scanMaxList 11 ps19 1536 3 (3*112) (hi19c.getD 112 []) = true := by decide +kernel
#time
theorem c113 : scanMaxList 11 ps19 1536 3 (3*113) (hi19c.getD 113 []) = true := by decide +kernel
#time
theorem c114 : scanMaxList 11 ps19 1536 3 (3*114) (hi19c.getD 114 []) = true := by decide +kernel
#time
theorem c115 : scanMaxList 11 ps19 1536 3 (3*115) (hi19c.getD 115 []) = true := by decide +kernel
#time
theorem c116 : scanMaxList 11 ps19 1536 3 (3*116) (hi19c.getD 116 []) = true := by decide +kernel
#time
theorem c117 : scanMaxList 11 ps19 1536 3 (3*117) (hi19c.getD 117 []) = true := by decide +kernel
#time
theorem c118 : scanMaxList 11 ps19 1536 3 (3*118) (hi19c.getD 118 []) = true := by decide +kernel
#time
theorem c119 : scanMaxList 11 ps19 1536 3 (3*119) (hi19c.getD 119 []) = true := by decide +kernel
#time
theorem c120 : scanMaxList 11 ps19 1536 3 (3*120) (hi19c.getD 120 []) = true := by decide +kernel
#time
theorem c121 : scanMaxList 11 ps19 1536 3 (3*121) (hi19c.getD 121 []) = true := by decide +kernel
#time
theorem c122 : scanMaxList 11 ps19 1536 3 (3*122) (hi19c.getD 122 []) = true := by decide +kernel
#time
theorem c123 : scanMaxList 11 ps19 1536 3 (3*123) (hi19c.getD 123 []) = true := by decide +kernel
#time
theorem c124 : scanMaxList 11 ps19 1536 3 (3*124) (hi19c.getD 124 []) = true := by decide +kernel
#time
theorem c125 : scanMaxList 11 ps19 1536 3 (3*125) (hi19c.getD 125 []) = true := by decide +kernel
#time
theorem c126 : scanMaxList 11 ps19 1536 3 (3*126) (hi19c.getD 126 []) = true := by decide +kernel
#time
theorem c127 : scanMaxList 11 ps19 1536 3 (3*127) (hi19c.getD 127 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 96 ≤ k) (h2 : k < 128) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P3
