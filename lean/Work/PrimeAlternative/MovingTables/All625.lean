import PrimeAlternative.MovingTables.GE625J40
import PrimeAlternative.MovingTables.GE625J44
import PrimeAlternative.MovingTables.GE625J85
import PrimeAlternative.MovingTables.GE625J89
import PrimeAlternative.MovingTables.GE625J93
import PrimeAlternative.MovingTables.GE625J97
import PrimeAlternative.MovingTables.GE625J101
import PrimeAlternative.MovingTables.GE625J105
import PrimeAlternative.MovingTables.GE625J109
import PrimeAlternative.MovingTables.GE625J113
import PrimeAlternative.MovingTables.GE625J117
import PrimeAlternative.MovingTables.GE625J33
import PrimeAlternative.MovingTables.GE625J37
import PrimeAlternative.MovingTables.GE625J49
import PrimeAlternative.MovingTables.GE625J51
import PrimeAlternative.MovingTables.GE625J55
import PrimeAlternative.MovingTables.GE625J59
import PrimeAlternative.MovingTables.GE625J63
import PrimeAlternative.MovingTables.GE625J67
import PrimeAlternative.MovingTables.GE625J71
import PrimeAlternative.MovingTables.GE625J75
import PrimeAlternative.MovingTables.GE625J79
import PrimeAlternative.MovingTables.GE625J83

namespace PrimeAlternative.MovingTables.All625
open LegendreP2.Skeleton Finset
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
abbrev r := GE625J40.r
abbrev job := GE625J40.job
structure Paid where
  idx : ℕ
  proof : ∀ pe : LegendreInputs.PrimeEstimates, OscillationJob r (job idx)
def paid : List Paid :=
  (GE625J40.entries.attach.map fun x => ⟨GE625J40.idx x.val,fun pe => GE625J40.osc pe x.val x.property⟩) ++
  (GE625J44.entries.attach.map fun x => ⟨GE625J44.idx x.val,fun pe => GE625J44.osc pe x.val x.property⟩) ++
  (GE625J85.entries.attach.map fun x => ⟨GE625J85.idx x.val,fun pe => GE625J85.osc pe x.val x.property⟩) ++
  (GE625J89.entries.attach.map fun x => ⟨GE625J89.idx x.val,fun pe => GE625J89.osc pe x.val x.property⟩) ++
  (GE625J93.entries.attach.map fun x => ⟨GE625J93.idx x.val,fun pe => GE625J93.osc pe x.val x.property⟩) ++
  (GE625J97.entries.attach.map fun x => ⟨GE625J97.idx x.val,fun pe => GE625J97.osc pe x.val x.property⟩) ++
  (GE625J101.entries.attach.map fun x => ⟨GE625J101.idx x.val,fun pe => GE625J101.osc pe x.val x.property⟩) ++
  (GE625J105.entries.attach.map fun x => ⟨GE625J105.idx x.val,fun pe => GE625J105.osc pe x.val x.property⟩) ++
  (GE625J109.entries.attach.map fun x => ⟨GE625J109.idx x.val,fun pe => GE625J109.osc pe x.val x.property⟩) ++
  (GE625J113.entries.attach.map fun x => ⟨GE625J113.idx x.val,fun pe => GE625J113.osc pe x.val x.property⟩) ++
  (GE625J117.entries.attach.map fun x => ⟨GE625J117.idx x.val,fun pe => GE625J117.osc pe x.val x.property⟩) ++
  (GE625J33.entries.attach.map fun x => ⟨GE625J33.idx x.val,fun pe => GE625J33.osc pe x.val x.property⟩) ++
  (GE625J37.entries.attach.map fun x => ⟨GE625J37.idx x.val,fun pe => GE625J37.osc pe x.val x.property⟩) ++
  (GE625J49.entries.attach.map fun x => ⟨GE625J49.idx x.val,fun pe => GE625J49.osc pe x.val x.property⟩) ++
  (GE625J51.entries.attach.map fun x => ⟨GE625J51.idx x.val,fun pe => GE625J51.osc pe x.val x.property⟩) ++
  (GE625J55.entries.attach.map fun x => ⟨GE625J55.idx x.val,fun pe => GE625J55.osc pe x.val x.property⟩) ++
  (GE625J59.entries.attach.map fun x => ⟨GE625J59.idx x.val,fun pe => GE625J59.osc pe x.val x.property⟩) ++
  (GE625J63.entries.attach.map fun x => ⟨GE625J63.idx x.val,fun pe => GE625J63.osc pe x.val x.property⟩) ++
  (GE625J67.entries.attach.map fun x => ⟨GE625J67.idx x.val,fun pe => GE625J67.osc pe x.val x.property⟩) ++
  (GE625J71.entries.attach.map fun x => ⟨GE625J71.idx x.val,fun pe => GE625J71.osc pe x.val x.property⟩) ++
  (GE625J75.entries.attach.map fun x => ⟨GE625J75.idx x.val,fun pe => GE625J75.osc pe x.val x.property⟩) ++
  (GE625J79.entries.attach.map fun x => ⟨GE625J79.idx x.val,fun pe => GE625J79.osc pe x.val x.property⟩) ++
  (GE625J83.entries.attach.map fun x => ⟨GE625J83.idx x.val,fun pe => GE625J83.osc pe x.val x.property⟩)
theorem exactly : (paid.map Paid.idx).toFinset=Icc 33 118 := by decide +kernel

theorem oscillation (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : 33≤j) (high : j≤118) :
    OscillationJob r (job j) := by
  have h : j∈(paid.map Paid.idx).toFinset := exactly ▸ mem_Icc.mpr ⟨low,high⟩
  obtain ⟨a,_,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ea ▸ a.proof pe
#print axioms oscillation
end
end PrimeAlternative.MovingTables.All625
