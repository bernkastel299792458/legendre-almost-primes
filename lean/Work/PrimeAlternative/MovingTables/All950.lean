import PrimeAlternative.MovingTables.GE950J69
import PrimeAlternative.MovingTables.GE950J73
import PrimeAlternative.MovingTables.GE950J77
import PrimeAlternative.MovingTables.GE950J20
import PrimeAlternative.MovingTables.GE950J23
import PrimeAlternative.MovingTables.GE950J27
import PrimeAlternative.MovingTables.GE950J31
import PrimeAlternative.MovingTables.GE950J35
import PrimeAlternative.MovingTables.GE950J39
import PrimeAlternative.MovingTables.GE950J43
import PrimeAlternative.MovingTables.GE950J47
import PrimeAlternative.MovingTables.GE950J51
import PrimeAlternative.MovingTables.GE950J55
import PrimeAlternative.MovingTables.GE950J59
import PrimeAlternative.MovingTables.GE950J63
import PrimeAlternative.MovingTables.GE950J67

namespace PrimeAlternative.MovingTables.All950
open LegendreP2.Skeleton Finset
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
abbrev r := GE950J69.r
abbrev job := GE950J69.job
structure Paid where
  idx : ℕ
  proof : ∀ pe : LegendreInputs.PrimeEstimates, OscillationJob r (job idx)
def paid : List Paid :=
  (GE950J69.entries.attach.map fun x => ⟨GE950J69.idx x.val,fun pe => GE950J69.osc pe x.val x.property⟩) ++
  (GE950J73.entries.attach.map fun x => ⟨GE950J73.idx x.val,fun pe => GE950J73.osc pe x.val x.property⟩) ++
  (GE950J77.entries.attach.map fun x => ⟨GE950J77.idx x.val,fun pe => GE950J77.osc pe x.val x.property⟩) ++
  (GE950J20.entries.attach.map fun x => ⟨GE950J20.idx x.val,fun pe => GE950J20.osc pe x.val x.property⟩) ++
  (GE950J23.entries.attach.map fun x => ⟨GE950J23.idx x.val,fun pe => GE950J23.osc pe x.val x.property⟩) ++
  (GE950J27.entries.attach.map fun x => ⟨GE950J27.idx x.val,fun pe => GE950J27.osc pe x.val x.property⟩) ++
  (GE950J31.entries.attach.map fun x => ⟨GE950J31.idx x.val,fun pe => GE950J31.osc pe x.val x.property⟩) ++
  (GE950J35.entries.attach.map fun x => ⟨GE950J35.idx x.val,fun pe => GE950J35.osc pe x.val x.property⟩) ++
  (GE950J39.entries.attach.map fun x => ⟨GE950J39.idx x.val,fun pe => GE950J39.osc pe x.val x.property⟩) ++
  (GE950J43.entries.attach.map fun x => ⟨GE950J43.idx x.val,fun pe => GE950J43.osc pe x.val x.property⟩) ++
  (GE950J47.entries.attach.map fun x => ⟨GE950J47.idx x.val,fun pe => GE950J47.osc pe x.val x.property⟩) ++
  (GE950J51.entries.attach.map fun x => ⟨GE950J51.idx x.val,fun pe => GE950J51.osc pe x.val x.property⟩) ++
  (GE950J55.entries.attach.map fun x => ⟨GE950J55.idx x.val,fun pe => GE950J55.osc pe x.val x.property⟩) ++
  (GE950J59.entries.attach.map fun x => ⟨GE950J59.idx x.val,fun pe => GE950J59.osc pe x.val x.property⟩) ++
  (GE950J63.entries.attach.map fun x => ⟨GE950J63.idx x.val,fun pe => GE950J63.osc pe x.val x.property⟩) ++
  (GE950J67.entries.attach.map fun x => ⟨GE950J67.idx x.val,fun pe => GE950J67.osc pe x.val x.property⟩)
theorem exactly : (paid.map Paid.idx).toFinset=Icc 20 77 := by decide +kernel

theorem oscillation (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : 20≤j) (high : j≤77) :
    OscillationJob r (job j) := by
  have h : j∈(paid.map Paid.idx).toFinset := exactly ▸ mem_Icc.mpr ⟨low,high⟩
  obtain ⟨a,_,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ea ▸ a.proof pe
#print axioms oscillation
end
end PrimeAlternative.MovingTables.All950
