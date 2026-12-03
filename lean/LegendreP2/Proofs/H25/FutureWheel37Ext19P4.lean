import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 384..479. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P4
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c128 : scanMaxList 11 ps19 1536 3 (3*128) (hi19c.getD 128 []) = true := by decide +kernel
#time
theorem c129 : scanMaxList 11 ps19 1536 3 (3*129) (hi19c.getD 129 []) = true := by decide +kernel
#time
theorem c130 : scanMaxList 11 ps19 1536 3 (3*130) (hi19c.getD 130 []) = true := by decide +kernel
#time
theorem c131 : scanMaxList 11 ps19 1536 3 (3*131) (hi19c.getD 131 []) = true := by decide +kernel
#time
theorem c132 : scanMaxList 11 ps19 1536 3 (3*132) (hi19c.getD 132 []) = true := by decide +kernel
#time
theorem c133 : scanMaxList 11 ps19 1536 3 (3*133) (hi19c.getD 133 []) = true := by decide +kernel
#time
theorem c134 : scanMaxList 11 ps19 1536 3 (3*134) (hi19c.getD 134 []) = true := by decide +kernel
#time
theorem c135 : scanMaxList 11 ps19 1536 3 (3*135) (hi19c.getD 135 []) = true := by decide +kernel
#time
theorem c136 : scanMaxList 11 ps19 1536 3 (3*136) (hi19c.getD 136 []) = true := by decide +kernel
#time
theorem c137 : scanMaxList 11 ps19 1536 3 (3*137) (hi19c.getD 137 []) = true := by decide +kernel
#time
theorem c138 : scanMaxList 11 ps19 1536 3 (3*138) (hi19c.getD 138 []) = true := by decide +kernel
#time
theorem c139 : scanMaxList 11 ps19 1536 3 (3*139) (hi19c.getD 139 []) = true := by decide +kernel
#time
theorem c140 : scanMaxList 11 ps19 1536 3 (3*140) (hi19c.getD 140 []) = true := by decide +kernel
#time
theorem c141 : scanMaxList 11 ps19 1536 3 (3*141) (hi19c.getD 141 []) = true := by decide +kernel
#time
theorem c142 : scanMaxList 11 ps19 1536 3 (3*142) (hi19c.getD 142 []) = true := by decide +kernel
#time
theorem c143 : scanMaxList 11 ps19 1536 3 (3*143) (hi19c.getD 143 []) = true := by decide +kernel
#time
theorem c144 : scanMaxList 11 ps19 1536 3 (3*144) (hi19c.getD 144 []) = true := by decide +kernel
#time
theorem c145 : scanMaxList 11 ps19 1536 3 (3*145) (hi19c.getD 145 []) = true := by decide +kernel
#time
theorem c146 : scanMaxList 11 ps19 1536 3 (3*146) (hi19c.getD 146 []) = true := by decide +kernel
#time
theorem c147 : scanMaxList 11 ps19 1536 3 (3*147) (hi19c.getD 147 []) = true := by decide +kernel
#time
theorem c148 : scanMaxList 11 ps19 1536 3 (3*148) (hi19c.getD 148 []) = true := by decide +kernel
#time
theorem c149 : scanMaxList 11 ps19 1536 3 (3*149) (hi19c.getD 149 []) = true := by decide +kernel
#time
theorem c150 : scanMaxList 11 ps19 1536 3 (3*150) (hi19c.getD 150 []) = true := by decide +kernel
#time
theorem c151 : scanMaxList 11 ps19 1536 3 (3*151) (hi19c.getD 151 []) = true := by decide +kernel
#time
theorem c152 : scanMaxList 11 ps19 1536 3 (3*152) (hi19c.getD 152 []) = true := by decide +kernel
#time
theorem c153 : scanMaxList 11 ps19 1536 3 (3*153) (hi19c.getD 153 []) = true := by decide +kernel
#time
theorem c154 : scanMaxList 11 ps19 1536 3 (3*154) (hi19c.getD 154 []) = true := by decide +kernel
#time
theorem c155 : scanMaxList 11 ps19 1536 3 (3*155) (hi19c.getD 155 []) = true := by decide +kernel
#time
theorem c156 : scanMaxList 11 ps19 1536 3 (3*156) (hi19c.getD 156 []) = true := by decide +kernel
#time
theorem c157 : scanMaxList 11 ps19 1536 3 (3*157) (hi19c.getD 157 []) = true := by decide +kernel
#time
theorem c158 : scanMaxList 11 ps19 1536 3 (3*158) (hi19c.getD 158 []) = true := by decide +kernel
#time
theorem c159 : scanMaxList 11 ps19 1536 3 (3*159) (hi19c.getD 159 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 128 ≤ k) (h2 : k < 160) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P4
