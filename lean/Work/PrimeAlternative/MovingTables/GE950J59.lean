import ResDC950_48
import PrimeAlternative.MovingPhysical

namespace PrimeAlternative.MovingTables.GE950J59
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev r := K1Next.Wide.ResDC950_48.r
abbrev job := K1Next.Wide.ResDC950_48.job
structure Entry where
  pos : Fin 14
  gram : ℚ
  root : ℚ
def entries : List Entry := [⟨4,112,(107/1000:ℚ)⟩, ⟨5,110,(107/1000:ℚ)⟩, ⟨6,109,(53/500:ℚ)⟩, ⟨7,107,(21/200:ℚ)⟩]
def base (x : Entry) := K1Next.Wide.ResDC950_48.rows[x.pos.val]'(x.pos.isLt)
def idx (x : Entry) := (base x).idx
def check (x : Entry) := let v:=base x; MovingGE.tests r (job v.idx).block v.rad v.cut v.kappa (K1Next.Wide.ResDC950_48.cap v) x.gram x.root
theorem checked : entries.all check=true := by decide +kernel
theorem osc (pe : LegendreInputs.PrimeEstimates) (x : Entry) (hx : x∈entries) :
    OscillationJob r (job (idx x)) := by
  let v:=base x
  have mem : v∈K1Next.Wide.ResDC950_48.rows := List.getElem_mem ..
  obtain ⟨m,dc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_48.checked v mem)
  have ac := MovingGE.nonzero pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut v.kappa (K1Next.Wide.ResDC950_48.cap v) x.gram x.root (List.all_eq_true.mp checked x hx)
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut v.kappa (K1Next.Wide.ResDC950_48.cap v) (of_decide_eq_true m).1 dc .ge ac
#print axioms osc
end
end PrimeAlternative.MovingTables.GE950J59
