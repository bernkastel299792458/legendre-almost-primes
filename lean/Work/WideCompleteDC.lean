import AllSquareFees
import WideSigned
import DC565_0
import DC565_16
import DC565_32
import DC565_48
import DC565_64
import ResDC565_0
import ResDC565_16
import ResDC565_32
import OddDC565_0
import OddDC565_18
import OddDC565_36
import OddDC565_54
import DC625_0
import DC625_16
import DC625_32
import ResDC625_0
import ResDC625_16
import ResDC625_32
import ResDC625_48
import ResDC625_64
import OddDC625_0
import OddDC625_18
import OddDC625_36
import OddDC625_54
import DC950_0
import ResDC950_0
import ResDC950_16
import ResDC950_32
import ResDC950_48
import OddDC950_0
import OddDC950_18
import OddDC950_36
namespace K1Next.Wide.CompleteDC
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def listed565 (b : BlockJob) : Prop :=
  (∃ v∈DC565_0.rows, DC565_0.job v.idx=b) ∨
  (∃ v∈DC565_16.rows, DC565_16.job v.idx=b) ∨
  (∃ v∈DC565_32.rows, DC565_32.job v.idx=b) ∨
  (∃ v∈DC565_48.rows, DC565_48.job v.idx=b) ∨
  (∃ v∈DC565_64.rows, DC565_64.job v.idx=b) ∨
  (∃ v∈ResDC565_0.rows, ResDC565_0.job v.idx=b) ∨
  (∃ v∈ResDC565_16.rows, ResDC565_16.job v.idx=b) ∨
  (∃ v∈ResDC565_32.rows, ResDC565_32.job v.idx=b) ∨
  (∃ v∈OddDC565_0.rows, OddDC565_0.job v.idx=b) ∨
  (∃ v∈OddDC565_18.rows, OddDC565_18.job v.idx=b) ∨
  (∃ v∈OddDC565_36.rows, OddDC565_36.job v.idx=b) ∨
  (∃ v∈OddDC565_54.rows, OddDC565_54.job v.idx=b)
def nonzero565 (b : BlockJob) : Prop :=
  (∀ v∈DC565_0.rows, DC565_0.job v.idx=b → NonzeroJob v.layout r565 b.block v.rad v.kappa (DC565_0.cap v)) ∧
  (∀ v∈DC565_16.rows, DC565_16.job v.idx=b → NonzeroJob v.layout r565 b.block v.rad v.kappa (DC565_16.cap v)) ∧
  (∀ v∈DC565_32.rows, DC565_32.job v.idx=b → NonzeroJob v.layout r565 b.block v.rad v.kappa (DC565_32.cap v)) ∧
  (∀ v∈DC565_48.rows, DC565_48.job v.idx=b → NonzeroJob v.layout r565 b.block v.rad v.kappa (DC565_48.cap v)) ∧
  (∀ v∈DC565_64.rows, DC565_64.job v.idx=b → NonzeroJob v.layout r565 b.block v.rad v.kappa (DC565_64.cap v)) ∧
  (∀ v∈ResDC565_0.rows, ResDC565_0.job v.idx=b → RestrictedNonzero v.layout r565 b.block v.rad v.cut v.kappa (ResDC565_0.cap v)) ∧
  (∀ v∈ResDC565_16.rows, ResDC565_16.job v.idx=b → RestrictedNonzero v.layout r565 b.block v.rad v.cut v.kappa (ResDC565_16.cap v)) ∧
  (∀ v∈ResDC565_32.rows, ResDC565_32.job v.idx=b → RestrictedNonzero v.layout r565 b.block v.rad v.cut v.kappa (ResDC565_32.cap v)) ∧
  (∀ v∈OddDC565_0.rows, OddDC565_0.job v.idx=b → OddNonzero r565 b.block v.lev v.cut v.kappa (OddDC565_0.cap v)) ∧
  (∀ v∈OddDC565_18.rows, OddDC565_18.job v.idx=b → OddNonzero r565 b.block v.lev v.cut v.kappa (OddDC565_18.cap v)) ∧
  (∀ v∈OddDC565_36.rows, OddDC565_36.job v.idx=b → OddNonzero r565 b.block v.lev v.cut v.kappa (OddDC565_36.cap v)) ∧
  (∀ v∈OddDC565_54.rows, OddDC565_54.job v.idx=b → OddNonzero r565 b.block v.lev v.cut v.kappa (OddDC565_54.cap v))
theorem osc565 (pe : LegendreInputs.PrimeEstimates) {b : BlockJob} (listed : listed565 b) (ac : nonzero565 b) : OscillationJob r565 b := by
  rcases listed with v | v | v | v | v | v | v | v | v | v | v | v
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC565_0.osc pe c hc (ac.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC565_16.osc pe c hc (ac.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC565_32.osc pe c hc (ac.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC565_48.osc pe c hc (ac.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC565_64.osc pe c hc (ac.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC565_0.osc pe c hc (ac.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC565_16.osc pe c hc (ac.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC565_32.osc pe c hc (ac.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC565_0.osc pe c hc (ac.2.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC565_18.osc pe c hc (ac.2.2.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC565_36.osc pe c hc (ac.2.2.2.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC565_54.osc pe c hc (ac.2.2.2.2.2.2.2.2.2.2.2 c hc rfl)
def listed625 (b : BlockJob) : Prop :=
  (∃ v∈DC625_0.rows, DC625_0.job v.idx=b) ∨
  (∃ v∈DC625_16.rows, DC625_16.job v.idx=b) ∨
  (∃ v∈DC625_32.rows, DC625_32.job v.idx=b) ∨
  (∃ v∈ResDC625_0.rows, ResDC625_0.job v.idx=b) ∨
  (∃ v∈ResDC625_16.rows, ResDC625_16.job v.idx=b) ∨
  (∃ v∈ResDC625_32.rows, ResDC625_32.job v.idx=b) ∨
  (∃ v∈ResDC625_48.rows, ResDC625_48.job v.idx=b) ∨
  (∃ v∈ResDC625_64.rows, ResDC625_64.job v.idx=b) ∨
  (∃ v∈OddDC625_0.rows, OddDC625_0.job v.idx=b) ∨
  (∃ v∈OddDC625_18.rows, OddDC625_18.job v.idx=b) ∨
  (∃ v∈OddDC625_36.rows, OddDC625_36.job v.idx=b) ∨
  (∃ v∈OddDC625_54.rows, OddDC625_54.job v.idx=b)
def nonzero625 (b : BlockJob) : Prop :=
  (∀ v∈DC625_0.rows, DC625_0.job v.idx=b → NonzeroJob v.layout r625 b.block v.rad v.kappa (DC625_0.cap v)) ∧
  (∀ v∈DC625_16.rows, DC625_16.job v.idx=b → NonzeroJob v.layout r625 b.block v.rad v.kappa (DC625_16.cap v)) ∧
  (∀ v∈DC625_32.rows, DC625_32.job v.idx=b → NonzeroJob v.layout r625 b.block v.rad v.kappa (DC625_32.cap v)) ∧
  (∀ v∈ResDC625_0.rows, ResDC625_0.job v.idx=b → RestrictedNonzero v.layout r625 b.block v.rad v.cut v.kappa (ResDC625_0.cap v)) ∧
  (∀ v∈ResDC625_16.rows, ResDC625_16.job v.idx=b → RestrictedNonzero v.layout r625 b.block v.rad v.cut v.kappa (ResDC625_16.cap v)) ∧
  (∀ v∈ResDC625_32.rows, ResDC625_32.job v.idx=b → RestrictedNonzero v.layout r625 b.block v.rad v.cut v.kappa (ResDC625_32.cap v)) ∧
  (∀ v∈ResDC625_48.rows, ResDC625_48.job v.idx=b → RestrictedNonzero v.layout r625 b.block v.rad v.cut v.kappa (ResDC625_48.cap v)) ∧
  (∀ v∈ResDC625_64.rows, ResDC625_64.job v.idx=b → RestrictedNonzero v.layout r625 b.block v.rad v.cut v.kappa (ResDC625_64.cap v)) ∧
  (∀ v∈OddDC625_0.rows, OddDC625_0.job v.idx=b → OddNonzero r625 b.block v.lev v.cut v.kappa (OddDC625_0.cap v)) ∧
  (∀ v∈OddDC625_18.rows, OddDC625_18.job v.idx=b → OddNonzero r625 b.block v.lev v.cut v.kappa (OddDC625_18.cap v)) ∧
  (∀ v∈OddDC625_36.rows, OddDC625_36.job v.idx=b → OddNonzero r625 b.block v.lev v.cut v.kappa (OddDC625_36.cap v)) ∧
  (∀ v∈OddDC625_54.rows, OddDC625_54.job v.idx=b → OddNonzero r625 b.block v.lev v.cut v.kappa (OddDC625_54.cap v))
theorem osc625 (pe : LegendreInputs.PrimeEstimates) {b : BlockJob} (listed : listed625 b) (ac : nonzero625 b) : OscillationJob r625 b := by
  rcases listed with v | v | v | v | v | v | v | v | v | v | v | v
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC625_0.osc pe c hc (ac.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC625_16.osc pe c hc (ac.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC625_32.osc pe c hc (ac.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC625_0.osc pe c hc (ac.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC625_16.osc pe c hc (ac.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC625_32.osc pe c hc (ac.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC625_48.osc pe c hc (ac.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC625_64.osc pe c hc (ac.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC625_0.osc pe c hc (ac.2.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC625_18.osc pe c hc (ac.2.2.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC625_36.osc pe c hc (ac.2.2.2.2.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC625_54.osc pe c hc (ac.2.2.2.2.2.2.2.2.2.2.2 c hc rfl)
def listed950 (b : BlockJob) : Prop :=
  (∃ v∈DC950_0.rows, DC950_0.job v.idx=b) ∨
  (∃ v∈ResDC950_0.rows, ResDC950_0.job v.idx=b) ∨
  (∃ v∈ResDC950_16.rows, ResDC950_16.job v.idx=b) ∨
  (∃ v∈ResDC950_32.rows, ResDC950_32.job v.idx=b) ∨
  (∃ v∈ResDC950_48.rows, ResDC950_48.job v.idx=b) ∨
  (∃ v∈OddDC950_0.rows, OddDC950_0.job v.idx=b) ∨
  (∃ v∈OddDC950_18.rows, OddDC950_18.job v.idx=b) ∨
  (∃ v∈OddDC950_36.rows, OddDC950_36.job v.idx=b)
def nonzero950 (b : BlockJob) : Prop :=
  (∀ v∈DC950_0.rows, DC950_0.job v.idx=b → NonzeroJob v.layout Ray.r b.block v.rad v.kappa (DC950_0.cap v)) ∧
  (∀ v∈ResDC950_0.rows, ResDC950_0.job v.idx=b → RestrictedNonzero v.layout Ray.r b.block v.rad v.cut v.kappa (ResDC950_0.cap v)) ∧
  (∀ v∈ResDC950_16.rows, ResDC950_16.job v.idx=b → RestrictedNonzero v.layout Ray.r b.block v.rad v.cut v.kappa (ResDC950_16.cap v)) ∧
  (∀ v∈ResDC950_32.rows, ResDC950_32.job v.idx=b → RestrictedNonzero v.layout Ray.r b.block v.rad v.cut v.kappa (ResDC950_32.cap v)) ∧
  (∀ v∈ResDC950_48.rows, ResDC950_48.job v.idx=b → RestrictedNonzero v.layout Ray.r b.block v.rad v.cut v.kappa (ResDC950_48.cap v)) ∧
  (∀ v∈OddDC950_0.rows, OddDC950_0.job v.idx=b → OddNonzero Ray.r b.block v.lev v.cut v.kappa (OddDC950_0.cap v)) ∧
  (∀ v∈OddDC950_18.rows, OddDC950_18.job v.idx=b → OddNonzero Ray.r b.block v.lev v.cut v.kappa (OddDC950_18.cap v)) ∧
  (∀ v∈OddDC950_36.rows, OddDC950_36.job v.idx=b → OddNonzero Ray.r b.block v.lev v.cut v.kappa (OddDC950_36.cap v))
theorem osc950 (pe : LegendreInputs.PrimeEstimates) {b : BlockJob} (listed : listed950 b) (ac : nonzero950 b) : OscillationJob Ray.r b := by
  rcases listed with v | v | v | v | v | v | v | v
  · obtain ⟨c,hc,rfl⟩ := v
    exact DC950_0.osc pe c hc (ac.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC950_0.osc pe c hc (ac.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC950_16.osc pe c hc (ac.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC950_32.osc pe c hc (ac.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact ResDC950_48.osc pe c hc (ac.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC950_0.osc pe c hc (ac.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC950_18.osc pe c hc (ac.2.2.2.2.2.2.1 c hc rfl)
  · obtain ⟨c,hc,rfl⟩ := v
    exact OddDC950_36.osc pe c hc (ac.2.2.2.2.2.2.2 c hc rfl)
def keys565 : List ℕ := (DC565_0.rows.map DC565_0.Entry.idx)++(DC565_16.rows.map DC565_16.Entry.idx)++(DC565_32.rows.map DC565_32.Entry.idx)++(DC565_48.rows.map DC565_48.Entry.idx)++(DC565_64.rows.map DC565_64.Entry.idx)++(ResDC565_0.rows.map ResDC565_0.Entry.idx)++(ResDC565_16.rows.map ResDC565_16.Entry.idx)++(ResDC565_32.rows.map ResDC565_32.Entry.idx)++(OddDC565_0.rows.map OddDC565_0.Entry.idx)++(OddDC565_18.rows.map OddDC565_18.Entry.idx)++(OddDC565_36.rows.map OddDC565_36.Entry.idx)++(OddDC565_54.rows.map OddDC565_54.Entry.idx)
theorem census565 : ((List.range 168).all (fun j=>decide (j∈keys565)))=true ∧ keys565.Nodup ∧ keys565.length=168 := by decide +kernel
theorem listedOf565 (j : ℕ) (b : BlockJob) (hj : plan565.jobs[j]?=some b) (lt : j<168) : listed565 b := by
  have hit : j∈keys565 := of_decide_eq_true (List.all_eq_true.mp census565.1 j (List.mem_range.mpr lt))
  simp only [keys565,List.mem_append,List.mem_map,or_assoc] at hit
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · obtain ⟨v,mem,rfl⟩ := hit
    left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; right; right; right; refine ⟨v,mem,?_⟩
    change (plan565.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
def keys625 : List ℕ := (DC625_0.rows.map DC625_0.Entry.idx)++(DC625_16.rows.map DC625_16.Entry.idx)++(DC625_32.rows.map DC625_32.Entry.idx)++(ResDC625_0.rows.map ResDC625_0.Entry.idx)++(ResDC625_16.rows.map ResDC625_16.Entry.idx)++(ResDC625_32.rows.map ResDC625_32.Entry.idx)++(ResDC625_48.rows.map ResDC625_48.Entry.idx)++(ResDC625_64.rows.map ResDC625_64.Entry.idx)++(OddDC625_0.rows.map OddDC625_0.Entry.idx)++(OddDC625_18.rows.map OddDC625_18.Entry.idx)++(OddDC625_36.rows.map OddDC625_36.Entry.idx)++(OddDC625_54.rows.map OddDC625_54.Entry.idx)
theorem census625 : ((List.range 165).all (fun j=>decide (j∈keys625)))=true ∧ keys625.Nodup ∧ keys625.length=165 := by decide +kernel
theorem listedOf625 (j : ℕ) (b : BlockJob) (hj : plan625.jobs[j]?=some b) (lt : j<165) : listed625 b := by
  have hit : j∈keys625 := of_decide_eq_true (List.all_eq_true.mp census625.1 j (List.mem_range.mpr lt))
  simp only [keys625,List.mem_append,List.mem_map,or_assoc] at hit
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · obtain ⟨v,mem,rfl⟩ := hit
    left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; right; right; right; right; refine ⟨v,mem,?_⟩
    change (plan625.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
def keys950 : List ℕ := (DC950_0.rows.map DC950_0.Entry.idx)++(ResDC950_0.rows.map ResDC950_0.Entry.idx)++(ResDC950_16.rows.map ResDC950_16.Entry.idx)++(ResDC950_32.rows.map ResDC950_32.Entry.idx)++(ResDC950_48.rows.map ResDC950_48.Entry.idx)++(OddDC950_0.rows.map OddDC950_0.Entry.idx)++(OddDC950_18.rows.map OddDC950_18.Entry.idx)++(OddDC950_36.rows.map OddDC950_36.Entry.idx)
theorem census950 : ((List.range 112).all (fun j=>decide (j∈keys950)))=true ∧ keys950.Nodup ∧ keys950.length=112 := by decide +kernel
theorem listedOf950 (j : ℕ) (b : BlockJob) (hj : Ray.terminalPlan.jobs[j]?=some b) (lt : j<112) : listed950 b := by
  have hit : j∈keys950 := of_decide_eq_true (List.all_eq_true.mp census950.1 j (List.mem_range.mpr lt))
  simp only [keys950,List.mem_append,List.mem_map,or_assoc] at hit
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit
  · obtain ⟨v,mem,rfl⟩ := hit
    left; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; left; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; left; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; left; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; left; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
  · obtain ⟨v,mem,rfl⟩ := hit
    right; right; right; right; right; right; right; refine ⟨v,mem,?_⟩
    change (Ray.terminalPlan.jobs[v.idx]?.getD job565_0)=b
    simp [hj]
def listed (i : Fin 2) (b : BlockJob) : Prop := if i=0 then listed565 b else listed625 b
def nonzero (i : Fin 2) (b : BlockJob) : Prop := if i=0 then nonzero565 b else nonzero625 b
theorem osc (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) {b : BlockJob} (h : listed i b) (a : nonzero i b) : OscillationJob (finiteRow i) b := by
  fin_cases i
  · exact osc565 pe h a
  · exact osc625 pe h a
theorem listedIndex (i : Fin 2) (j : ℕ) (b : BlockJob) (hj : (K1Next.OddFinal.frozen i).jobs[j]?=some b) (lt : j<K1Next.OddFinal.finiteCut i) : listed i b := by
  fin_cases i
  · exact listedOf565 j b hj lt
  · exact listedOf625 j b hj lt
structure Remaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → s∈b.block.steps → j<K1Next.OddFinal.finiteCut i → ¬ FullSquares.finiteCovered i b s → PrimeHeightJob (finiteRow i) b s
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<112 → ¬ FullSquares.cover950 b s → PrimeHeightJob Ray.r b s
  finiteNonzero : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (b : BlockJob), listed i b → nonzero i b
  rayNonzero : LegendreInputs.PrimeEstimates → ∀ b : BlockJob, listed950 b → nonzero950 b

theorem assemble (h : Remaining) : FullSquares.Remaining := by
  refine ⟨h.price,h.osc,h.finitePrice,?_,h.rayPrice,?_⟩
  · intro pe i j b hj bound model
    have hit := listedIndex i j b hj bound
    exact osc pe i hit (h.finiteNonzero pe i b hit)
  · intro pe j b hj bound model
    have hit := listedOf950 j b hj bound
    exact osc950 pe hit (h.rayNonzero pe b hit)

theorem remaining_to_final (h : Remaining) : LegendreP2.Final.Pending :=
  FullSquares.remaining_to_final (assemble h)
#print axioms remaining_to_final
end
end K1Next.Wide.CompleteDC

