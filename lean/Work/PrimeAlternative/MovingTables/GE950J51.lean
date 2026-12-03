import ResDC950_32
import PrimeAlternative.MovingPhysical

namespace PrimeAlternative.MovingTables.GE950J51
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev r := K1Next.Wide.ResDC950_32.r
abbrev job := K1Next.Wide.ResDC950_32.job
structure Entry where
  pos : Fin 16
  gram : ℚ
  root : ℚ
def entries : List Entry := [⟨12,125,(14/125:ℚ)⟩, ⟨13,123,(14/125:ℚ)⟩, ⟨14,122,(111/1000:ℚ)⟩, ⟨15,120,(11/100:ℚ)⟩]
def base (x : Entry) := K1Next.Wide.ResDC950_32.rows[x.pos.val]'(x.pos.isLt)
def idx (x : Entry) := (base x).idx
def check (x : Entry) := let v:=base x; MovingGE.tests r (job v.idx).block v.rad v.cut v.kappa (K1Next.Wide.ResDC950_32.cap v) x.gram x.root
theorem checked : entries.all check=true := by decide +kernel
theorem osc (pe : LegendreInputs.PrimeEstimates) (x : Entry) (hx : x∈entries) :
    OscillationJob r (job (idx x)) := by
  let v:=base x
  have mem : v∈K1Next.Wide.ResDC950_32.rows := List.getElem_mem ..
  obtain ⟨m,dc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_32.checked v mem)
  have ac := MovingGE.nonzero pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut v.kappa (K1Next.Wide.ResDC950_32.cap v) x.gram x.root (List.all_eq_true.mp checked x hx)
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut v.kappa (K1Next.Wide.ResDC950_32.cap v) (of_decide_eq_true m).1 dc .ge ac
#print axioms osc
end
end PrimeAlternative.MovingTables.GE950J51
