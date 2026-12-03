import PrimeAlternative.MovingTables.GE565J45
import PrimeAlternative.MovingTables.GE565J49
import PrimeAlternative.MovingTables.GE565J53
import PrimeAlternative.MovingTables.GE565J64
import PrimeAlternative.MovingTables.GE565J72
import PrimeAlternative.MovingTables.GE565J76
import PrimeAlternative.MovingTables.GE565J80
import PrimeAlternative.MovingTables.GE565J84
import PrimeAlternative.MovingTables.GE565J88
import PrimeAlternative.MovingTables.GE565J92
import PrimeAlternative.MovingTables.GE565J96
import PrimeAlternative.MovingTables.GE565J100
import PrimeAlternative.MovingTables.GE565J104
import PrimeAlternative.MovingTables.GE565J108
import PrimeAlternative.MovingTables.GE565J112
import PrimeAlternative.MovingTables.GE565J116
import PrimeAlternative.MovingTables.GE565J120
import PrimeAlternative.MovingTables.GE565J124
import PrimeAlternative.MovingTables.GE565J128
import PrimeAlternative.MovingTables.GE565J40
import PrimeAlternative.MovingTables.GE565J44
import PrimeAlternative.MovingTables.GE565J59
import PrimeAlternative.MovingTables.GE565J68

namespace PrimeAlternative.MovingTables.All565
open LegendreP2.Skeleton Finset
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
abbrev r := GE565J45.r
abbrev job := GE565J45.job
structure Paid where
  idx : ℕ
  proof : ∀ pe : LegendreInputs.PrimeEstimates, OscillationJob r (job idx)
def paid : List Paid :=
  (GE565J45.entries.attach.map fun x => ⟨GE565J45.idx x.val,fun pe => GE565J45.osc pe x.val x.property⟩) ++
  (GE565J49.entries.attach.map fun x => ⟨GE565J49.idx x.val,fun pe => GE565J49.osc pe x.val x.property⟩) ++
  (GE565J53.entries.attach.map fun x => ⟨GE565J53.idx x.val,fun pe => GE565J53.osc pe x.val x.property⟩) ++
  (GE565J64.entries.attach.map fun x => ⟨GE565J64.idx x.val,fun pe => GE565J64.osc pe x.val x.property⟩) ++
  (GE565J72.entries.attach.map fun x => ⟨GE565J72.idx x.val,fun pe => GE565J72.osc pe x.val x.property⟩) ++
  (GE565J76.entries.attach.map fun x => ⟨GE565J76.idx x.val,fun pe => GE565J76.osc pe x.val x.property⟩) ++
  (GE565J80.entries.attach.map fun x => ⟨GE565J80.idx x.val,fun pe => GE565J80.osc pe x.val x.property⟩) ++
  (GE565J84.entries.attach.map fun x => ⟨GE565J84.idx x.val,fun pe => GE565J84.osc pe x.val x.property⟩) ++
  (GE565J88.entries.attach.map fun x => ⟨GE565J88.idx x.val,fun pe => GE565J88.osc pe x.val x.property⟩) ++
  (GE565J92.entries.attach.map fun x => ⟨GE565J92.idx x.val,fun pe => GE565J92.osc pe x.val x.property⟩) ++
  (GE565J96.entries.attach.map fun x => ⟨GE565J96.idx x.val,fun pe => GE565J96.osc pe x.val x.property⟩) ++
  (GE565J100.entries.attach.map fun x => ⟨GE565J100.idx x.val,fun pe => GE565J100.osc pe x.val x.property⟩) ++
  (GE565J104.entries.attach.map fun x => ⟨GE565J104.idx x.val,fun pe => GE565J104.osc pe x.val x.property⟩) ++
  (GE565J108.entries.attach.map fun x => ⟨GE565J108.idx x.val,fun pe => GE565J108.osc pe x.val x.property⟩) ++
  (GE565J112.entries.attach.map fun x => ⟨GE565J112.idx x.val,fun pe => GE565J112.osc pe x.val x.property⟩) ++
  (GE565J116.entries.attach.map fun x => ⟨GE565J116.idx x.val,fun pe => GE565J116.osc pe x.val x.property⟩) ++
  (GE565J120.entries.attach.map fun x => ⟨GE565J120.idx x.val,fun pe => GE565J120.osc pe x.val x.property⟩) ++
  (GE565J124.entries.attach.map fun x => ⟨GE565J124.idx x.val,fun pe => GE565J124.osc pe x.val x.property⟩) ++
  (GE565J128.entries.attach.map fun x => ⟨GE565J128.idx x.val,fun pe => GE565J128.osc pe x.val x.property⟩) ++
  (GE565J40.entries.attach.map fun x => ⟨GE565J40.idx x.val,fun pe => GE565J40.osc pe x.val x.property⟩) ++
  (GE565J44.entries.attach.map fun x => ⟨GE565J44.idx x.val,fun pe => GE565J44.osc pe x.val x.property⟩) ++
  (GE565J59.entries.attach.map fun x => ⟨GE565J59.idx x.val,fun pe => GE565J59.osc pe x.val x.property⟩) ++
  (GE565J68.entries.attach.map fun x => ⟨GE565J68.idx x.val,fun pe => GE565J68.osc pe x.val x.property⟩)
theorem exactly : (paid.map Paid.idx).toFinset=Icc 40 128 := by decide +kernel

theorem oscillation (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : 40≤j) (high : j≤128) :
    OscillationJob r (job j) := by
  have h : j∈(paid.map Paid.idx).toFinset := exactly ▸ mem_Icc.mpr ⟨low,high⟩
  obtain ⟨a,_,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ea ▸ a.proof pe
#print axioms oscillation
end
end PrimeAlternative.MovingTables.All565
