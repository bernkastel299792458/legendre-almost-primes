import SmoothPrices.S8HybridBase
namespace K1Next.SmoothPrices.SparseWheel
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelTables QuotientTable
set_option maxRecDepth 350000
set_option maxHeartbeats 0
def h13 := useEven (push start 13) ShelfU2.value13
theorem h13_valid : Valid h13 := useEven_valid (push_valid start_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid13
def h17 := useEven (push h13 17) ShelfU2.value17
theorem h17_valid : Valid h17 := useEven_valid (push_valid h13_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid17
def h19 := useEven (tight19 (push h17 19)) ShelfU2.value19
theorem h19_valid : Valid h19 := useEven_valid (tight19_valid (push_valid h17_valid (by decide +kernel) (by decide +kernel)) rfl) ShelfU2.valid19
def h23 := useEven (push h19 23) ShelfU2.value23
theorem h23_valid : Valid h23 := useEven_valid (push_valid h19_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid23
def h29 := useEven (push h23 29) ShelfU2.value29
theorem h29_valid : Valid h29 := useEven_valid (push_valid h23_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid29
def h31 := useEven (push h29 31) ShelfU2.value31
theorem h31_valid : Valid h31 := useEven_valid (push_valid h29_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid31
def h37 := useEven (push h31 37) ShelfU2.value37
theorem h37_valid : Valid h37 := useEven_valid (push_valid h31_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid37
def h41 := useEven (push h37 41) ShelfU2.value41
theorem h41_valid : Valid h41 := useEven_valid (push_valid h37_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid41
def h43 := useEven (push h41 43) ShelfU2.value43
theorem h43_valid : Valid h43 := useEven_valid (push_valid h41_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid43
def h47 := useEven (push h43 47) ShelfU2.value47
theorem h47_valid : Valid h47 := useEven_valid (push_valid h43_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid47
def h53 := useEven (push h47 53) ShelfU2.value53
theorem h53_valid : Valid h53 := useEven_valid (push_valid h47_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid53
def h59 := useEven (push h53 59) ShelfU2.value59
theorem h59_valid : Valid h59 := useEven_valid (push_valid h53_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid59
def h61 := useEven (push h59 61) ShelfU2.value61
theorem h61_valid : Valid h61 := useEven_valid (push_valid h59_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid61
def h67 := useEven (push h61 67) ShelfU2.value67
theorem h67_valid : Valid h67 := useEven_valid (push_valid h61_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid67
def h71 := useEven (push h67 71) ShelfU2.value71
theorem h71_valid : Valid h71 := useEven_valid (push_valid h67_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid71
def h73 := useEven (push h71 73) ShelfU2.value73
theorem h73_valid : Valid h73 := useEven_valid (push_valid h71_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid73
def h79 := useEven (push h73 79) ShelfU2.value79
theorem h79_valid : Valid h79 := useEven_valid (push_valid h73_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid79
def h83 := useEven (push h79 83) ShelfU2.value83
theorem h83_valid : Valid h83 := useEven_valid (push_valid h79_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid83
def h89 := useEven (push h83 89) ShelfU2.value89
theorem h89_valid : Valid h89 := useEven_valid (push_valid h83_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid89
def h97 := useEven (push h89 97) ShelfU2.value97
theorem h97_valid : Valid h97 := useEven_valid (push_valid h89_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid97
def h101 := useEven (push h97 101) ShelfU2.value101
theorem h101_valid : Valid h101 := useEven_valid (push_valid h97_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid101
def h103 := useEven (push h101 103) ShelfU2.value103
theorem h103_valid : Valid h103 := useEven_valid (push_valid h101_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid103
def h107 := useEven (push h103 107) ShelfU2.value107
theorem h107_valid : Valid h107 := useEven_valid (push_valid h103_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid107
def h109 := useEven (push h107 109) ShelfU2.value109
theorem h109_valid : Valid h109 := useEven_valid (push_valid h107_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid109
def h113 := useEven (push h109 113) ShelfU2.value113
theorem h113_valid : Valid h113 := useEven_valid (push_valid h109_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid113
def h127 := useEven (push h113 127) ShelfU2.value127
theorem h127_valid : Valid h127 := useEven_valid (push_valid h113_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid127
def h131 := useEven (push h127 131) ShelfU2.value131
theorem h131_valid : Valid h131 := useEven_valid (push_valid h127_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid131
def h137 := useEven (push h131 137) ShelfU2.value137
theorem h137_valid : Valid h137 := useEven_valid (push_valid h131_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid137
def h139 := useEven (push h137 139) ShelfU2.value139
theorem h139_valid : Valid h139 := useEven_valid (push_valid h137_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid139
def h149 := useEven (push h139 149) ShelfU2.value149
theorem h149_valid : Valid h149 := useEven_valid (push_valid h139_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid149
def h151 := useEven (push h149 151) ShelfU2.value151
theorem h151_valid : Valid h151 := useEven_valid (push_valid h149_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid151
def h157 := useEven (push h151 157) ShelfU2.value157
theorem h157_valid : Valid h157 := useEven_valid (push_valid h151_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid157
def h163 := useEven (push h157 163) ShelfU2.value163
theorem h163_valid : Valid h163 := useEven_valid (push_valid h157_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid163
def h167 := useEven (push h163 167) ShelfU2.value167
theorem h167_valid : Valid h167 := useEven_valid (push_valid h163_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid167
def h173 := useEven (push h167 173) ShelfU2.value173
theorem h173_valid : Valid h173 := useEven_valid (push_valid h167_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid173
def h179 := useEven (push h173 179) ShelfU2.value179
theorem h179_valid : Valid h179 := useEven_valid (push_valid h173_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid179
def h181 := useEven (push h179 181) ShelfU2.value181
theorem h181_valid : Valid h181 := useEven_valid (push_valid h179_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid181
def h191 := useEven (push h181 191) ShelfU2.value191
theorem h191_valid : Valid h191 := useEven_valid (push_valid h181_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid191
def h193 := useEven (push h191 193) ShelfU2.value193
theorem h193_valid : Valid h193 := useEven_valid (push_valid h191_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid193
theorem cap113 (P : PrimeTail) (same : h113.modulus=P.wheel.period) (qs : List (ℕ×ℕ))
    (ok : qs.all (fun q=>decide (h113.upper q.1≤q.2))=true) : P.wheel.CapTable qs :=
  capsFromStage h113_valid P same qs ok
#print axioms cap113
theorem cap127 (P : PrimeTail) (same : h127.modulus=P.wheel.period) (qs : List (ℕ×ℕ))
    (ok : qs.all (fun q=>decide (h127.upper q.1≤q.2))=true) : P.wheel.CapTable qs :=
  capsFromStage h127_valid P same qs ok
#print axioms cap127
theorem cap151 (P : PrimeTail) (same : h151.modulus=P.wheel.period) (qs : List (ℕ×ℕ))
    (ok : qs.all (fun q=>decide (h151.upper q.1≤q.2))=true) : P.wheel.CapTable qs :=
  capsFromStage h151_valid P same qs ok
#print axioms cap151
theorem cap193 (P : PrimeTail) (same : h193.modulus=P.wheel.period) (qs : List (ℕ×ℕ))
    (ok : qs.all (fun q=>decide (h193.upper q.1≤q.2))=true) : P.wheel.CapTable qs :=
  capsFromStage h193_valid P same qs ok
#print axioms cap193
end K1Next.SmoothPrices.SparseWheel
