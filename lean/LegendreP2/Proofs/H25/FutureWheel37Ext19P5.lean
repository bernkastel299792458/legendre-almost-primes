import LegendreP2.Proofs.H25.FutureWheel37Data19

/-! S9 §5, L9 (row 37). Kernel scan of all 9699690 translates of the wheel 19#:
maxima for the widths 480..575. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Ext19P5
open LegendreP2.Proofs.H25.FutureWheel37Scan LegendreP2.Proofs.H25.FutureWheel37Base LegendreP2.Proofs.H25.FutureWheel37Data19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#time
theorem c160 : scanMaxList 11 ps19 1536 3 (3*160) (hi19c.getD 160 []) = true := by decide +kernel
#time
theorem c161 : scanMaxList 11 ps19 1536 3 (3*161) (hi19c.getD 161 []) = true := by decide +kernel
#time
theorem c162 : scanMaxList 11 ps19 1536 3 (3*162) (hi19c.getD 162 []) = true := by decide +kernel
#time
theorem c163 : scanMaxList 11 ps19 1536 3 (3*163) (hi19c.getD 163 []) = true := by decide +kernel
#time
theorem c164 : scanMaxList 11 ps19 1536 3 (3*164) (hi19c.getD 164 []) = true := by decide +kernel
#time
theorem c165 : scanMaxList 11 ps19 1536 3 (3*165) (hi19c.getD 165 []) = true := by decide +kernel
#time
theorem c166 : scanMaxList 11 ps19 1536 3 (3*166) (hi19c.getD 166 []) = true := by decide +kernel
#time
theorem c167 : scanMaxList 11 ps19 1536 3 (3*167) (hi19c.getD 167 []) = true := by decide +kernel
#time
theorem c168 : scanMaxList 11 ps19 1536 3 (3*168) (hi19c.getD 168 []) = true := by decide +kernel
#time
theorem c169 : scanMaxList 11 ps19 1536 3 (3*169) (hi19c.getD 169 []) = true := by decide +kernel
#time
theorem c170 : scanMaxList 11 ps19 1536 3 (3*170) (hi19c.getD 170 []) = true := by decide +kernel
#time
theorem c171 : scanMaxList 11 ps19 1536 3 (3*171) (hi19c.getD 171 []) = true := by decide +kernel
#time
theorem c172 : scanMaxList 11 ps19 1536 3 (3*172) (hi19c.getD 172 []) = true := by decide +kernel
#time
theorem c173 : scanMaxList 11 ps19 1536 3 (3*173) (hi19c.getD 173 []) = true := by decide +kernel
#time
theorem c174 : scanMaxList 11 ps19 1536 3 (3*174) (hi19c.getD 174 []) = true := by decide +kernel
#time
theorem c175 : scanMaxList 11 ps19 1536 3 (3*175) (hi19c.getD 175 []) = true := by decide +kernel
#time
theorem c176 : scanMaxList 11 ps19 1536 3 (3*176) (hi19c.getD 176 []) = true := by decide +kernel
#time
theorem c177 : scanMaxList 11 ps19 1536 3 (3*177) (hi19c.getD 177 []) = true := by decide +kernel
#time
theorem c178 : scanMaxList 11 ps19 1536 3 (3*178) (hi19c.getD 178 []) = true := by decide +kernel
#time
theorem c179 : scanMaxList 11 ps19 1536 3 (3*179) (hi19c.getD 179 []) = true := by decide +kernel
#time
theorem c180 : scanMaxList 11 ps19 1536 3 (3*180) (hi19c.getD 180 []) = true := by decide +kernel
#time
theorem c181 : scanMaxList 11 ps19 1536 3 (3*181) (hi19c.getD 181 []) = true := by decide +kernel
#time
theorem c182 : scanMaxList 11 ps19 1536 3 (3*182) (hi19c.getD 182 []) = true := by decide +kernel
#time
theorem c183 : scanMaxList 11 ps19 1536 3 (3*183) (hi19c.getD 183 []) = true := by decide +kernel
#time
theorem c184 : scanMaxList 11 ps19 1536 3 (3*184) (hi19c.getD 184 []) = true := by decide +kernel
#time
theorem c185 : scanMaxList 11 ps19 1536 3 (3*185) (hi19c.getD 185 []) = true := by decide +kernel
#time
theorem c186 : scanMaxList 11 ps19 1536 3 (3*186) (hi19c.getD 186 []) = true := by decide +kernel
#time
theorem c187 : scanMaxList 11 ps19 1536 3 (3*187) (hi19c.getD 187 []) = true := by decide +kernel
#time
theorem c188 : scanMaxList 11 ps19 1536 3 (3*188) (hi19c.getD 188 []) = true := by decide +kernel
#time
theorem c189 : scanMaxList 11 ps19 1536 3 (3*189) (hi19c.getD 189 []) = true := by decide +kernel
#time
theorem c190 : scanMaxList 11 ps19 1536 3 (3*190) (hi19c.getD 190 []) = true := by decide +kernel
#time
theorem c191 : scanMaxList 11 ps19 1536 3 (3*191) (hi19c.getD 191 []) = true := by decide +kernel

theorem all (k : ℕ) (h1 : 160 ≤ k) (h2 : k < 192) :
    scanMaxList 11 ps19 1536 3 (3*k) (hi19c.getD k []) = true := by
  interval_cases k
  exacts [c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191]

end LegendreP2.Proofs.H25.FutureWheel37Ext19P5
