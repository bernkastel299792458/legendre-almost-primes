import Row226Modes
import LegendreP2.Proofs.G25.WheelRange
namespace ClosedCusp.Height226
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem pay (j : BlockJob) (s : AbelStep) (model : j.model = .pointwise)
    (ok : profileTest Block16.row 228 s = true) (high : 1 ≤ 2*Block16.row.a + s.lo) :
    PrimeHeightJob Block16.row j s := by
  intro n hn hc q hq hstart
  have h := profileTest_paid (r:=Block16.row) (e:=s) (hi:=228) rfl ok high n hn hc q hq hstart
  simpa only [model,OuterKernel.remainderAt,add_zero] using h
def cell93_4 := job226_93.block.steps[4]
private theorem p93_4 : PrimeHeightJob Block16.row job226_93 cell93_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell94_2 := job226_94.block.steps[2]
private theorem p94_2 : PrimeHeightJob Block16.row job226_94 cell94_2 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell95_0 := job226_95.block.steps[0]
private theorem p95_0 : PrimeHeightJob Block16.row job226_95 cell95_0 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell95_1 := job226_95.block.steps[1]
private theorem p95_1 : PrimeHeightJob Block16.row job226_95 cell95_1 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell95_2 := job226_95.block.steps[2]
private theorem p95_2 : PrimeHeightJob Block16.row job226_95 cell95_2 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell95_3 := job226_95.block.steps[3]
private theorem p95_3 : PrimeHeightJob Block16.row job226_95 cell95_3 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell96_2 := job226_96.block.steps[2]
private theorem p96_2 : PrimeHeightJob Block16.row job226_96 cell96_2 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell97_4 := job226_97.block.steps[4]
private theorem p97_4 : PrimeHeightJob Block16.row job226_97 cell97_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell98_0 := job226_98.block.steps[0]
private theorem p98_0 : PrimeHeightJob Block16.row job226_98 cell98_0 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell98_1 := job226_98.block.steps[1]
private theorem p98_1 : PrimeHeightJob Block16.row job226_98 cell98_1 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell98_2 := job226_98.block.steps[2]
private theorem p98_2 : PrimeHeightJob Block16.row job226_98 cell98_2 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell98_3 := job226_98.block.steps[3]
private theorem p98_3 : PrimeHeightJob Block16.row job226_98 cell98_3 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell98_4 := job226_98.block.steps[4]
private theorem p98_4 : PrimeHeightJob Block16.row job226_98 cell98_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell99_0 := job226_99.block.steps[0]
private theorem p99_0 : PrimeHeightJob Block16.row job226_99 cell99_0 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell99_1 := job226_99.block.steps[1]
private theorem p99_1 : PrimeHeightJob Block16.row job226_99 cell99_1 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell99_2 := job226_99.block.steps[2]
private theorem p99_2 : PrimeHeightJob Block16.row job226_99 cell99_2 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell99_3 := job226_99.block.steps[3]
private theorem p99_3 : PrimeHeightJob Block16.row job226_99 cell99_3 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell99_4 := job226_99.block.steps[4]
private theorem p99_4 : PrimeHeightJob Block16.row job226_99 cell99_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell100_4 := job226_100.block.steps[4]
private theorem p100_4 : PrimeHeightJob Block16.row job226_100 cell100_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell101_0 := job226_101.block.steps[0]
private theorem p101_0 : PrimeHeightJob Block16.row job226_101 cell101_0 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell101_1 := job226_101.block.steps[1]
private theorem p101_1 : PrimeHeightJob Block16.row job226_101 cell101_1 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell102_2 := job226_102.block.steps[2]
private theorem p102_2 : PrimeHeightJob Block16.row job226_102 cell102_2 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell102_3 := job226_102.block.steps[3]
private theorem p102_3 : PrimeHeightJob Block16.row job226_102 cell102_3 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell102_4 := job226_102.block.steps[4]
private theorem p102_4 : PrimeHeightJob Block16.row job226_102 cell102_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell104_0 := job226_104.block.steps[0]
private theorem p104_0 : PrimeHeightJob Block16.row job226_104 cell104_0 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell104_1 := job226_104.block.steps[1]
private theorem p104_1 : PrimeHeightJob Block16.row job226_104 cell104_1 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell104_2 := job226_104.block.steps[2]
private theorem p104_2 : PrimeHeightJob Block16.row job226_104 cell104_2 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell104_3 := job226_104.block.steps[3]
private theorem p104_3 : PrimeHeightJob Block16.row job226_104 cell104_3 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell104_4 := job226_104.block.steps[4]
private theorem p104_4 : PrimeHeightJob Block16.row job226_104 cell104_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell106_3 := job226_106.block.steps[3]
private theorem p106_3 : PrimeHeightJob Block16.row job226_106 cell106_3 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell106_4 := job226_106.block.steps[4]
private theorem p106_4 : PrimeHeightJob Block16.row job226_106 cell106_4 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell107_0 := job226_107.block.steps[0]
private theorem p107_0 : PrimeHeightJob Block16.row job226_107 cell107_0 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def cell107_1 := job226_107.block.steps[1]
private theorem p107_1 : PrimeHeightJob Block16.row job226_107 cell107_1 :=
  pay _ _ rfl (by decide +kernel) (by decide +kernel)
def paid : List (BlockJob × AbelStep) := [
  (job226_93,cell93_4),
  (job226_94,cell94_2),
  (job226_95,cell95_0),
  (job226_95,cell95_1),
  (job226_95,cell95_2),
  (job226_95,cell95_3),
  (job226_96,cell96_2),
  (job226_97,cell97_4),
  (job226_98,cell98_0),
  (job226_98,cell98_1),
  (job226_98,cell98_2),
  (job226_98,cell98_3),
  (job226_98,cell98_4),
  (job226_99,cell99_0),
  (job226_99,cell99_1),
  (job226_99,cell99_2),
  (job226_99,cell99_3),
  (job226_99,cell99_4),
  (job226_100,cell100_4),
  (job226_101,cell101_0),
  (job226_101,cell101_1),
  (job226_102,cell102_2),
  (job226_102,cell102_3),
  (job226_102,cell102_4),
  (job226_104,cell104_0),
  (job226_104,cell104_1),
  (job226_104,cell104_2),
  (job226_104,cell104_3),
  (job226_104,cell104_4),
  (job226_106,cell106_3),
  (job226_106,cell106_4),
  (job226_107,cell107_0),
  (job226_107,cell107_1)]
theorem registered (j : BlockJob) (s : AbelStep) (h : (j,s) ∈ paid) : PrimeHeightJob Block16.row j s := by
  simp only [paid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact p93_4
  · exact p94_2
  · exact p95_0
  · exact p95_1
  · exact p95_2
  · exact p95_3
  · exact p96_2
  · exact p97_4
  · exact p98_0
  · exact p98_1
  · exact p98_2
  · exact p98_3
  · exact p98_4
  · exact p99_0
  · exact p99_1
  · exact p99_2
  · exact p99_3
  · exact p99_4
  · exact p100_4
  · exact p101_0
  · exact p101_1
  · exact p102_2
  · exact p102_3
  · exact p102_4
  · exact p104_0
  · exact p104_1
  · exact p104_2
  · exact p104_3
  · exact p104_4
  · exact p106_3
  · exact p106_4
  · exact p107_0
  · exact p107_1
theorem paid_count : paid.length = 33 := rfl
theorem row_counts : plan226.jobs.length = 109 ∧ (plan226.jobs.map (fun j => j.block.steps.length)).sum = 2501 := ⟨rfl,rfl⟩
#print axioms registered
#print axioms row_counts
end ClosedCusp.Height226
