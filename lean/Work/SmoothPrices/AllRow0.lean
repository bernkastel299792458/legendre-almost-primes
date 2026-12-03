import SmoothPrices.Restore
import SmoothPrices.Head0_0
import SmoothPrices.Head0_18
import SmoothPrices.Point0_0
namespace K1Next.SmoothPrices.Row0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly Ledger
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
private abbrev i : Fin 6 := 0
theorem atId {j : ℕ} {b : BlockJob} (eq : base.jobs[j]?=some b) : job j=b := by
  unfold job;rw [eq];rfl
def bundle (members : List ℕ) (prove : ∀pe:LegendreInputs.PrimeEstimates,∀j∈members,
    ∀s∈(job j).block.steps,PrimeHeightJob r (job j) s) : Ledger.Prices r base :=
  ⟨members,fun pe j mem b eq=>atId eq ▸ prove pe j mem⟩
theorem oldNone : (old i).all (fun j=>(Ledger.Row0.values[j]?.join).isNone)=true := by decide +kernel
def prior : Ledger.Prices r base := ⟨old i,fun pe j hj b eq=>
  previous pe hj (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp oldNone j hj)) eq⟩
def families : List (Ledger.Prices r base) := [prior,bundle Head0.slots Head0.paid,bundle Head18.slots Head18.paid,bundle Point0.slots Point0.paid]
theorem allCovered : (List.range base.jobs.length).all (fun j=>families.any (fun f=>f.slots.contains j))=true := by decide +kernel
theorem fullPrice (pe : LegendreInputs.PrimeEstimates) : ∀ b∈base.jobs,∀s∈b.block.steps, PrimeHeightJob r b s :=
  Ledger.assemble allCovered pe
theorem good (pe : LegendreInputs.PrimeEstimates) (osc : ∀(j:ℕ) (b:BlockJob),(multiPlan i).jobs[j]?=some b →
    b.model≠.pointwise → OscillationJob r b) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n :=
  Ledger.good pe r (Q4.k1Row_mem 0 (by decide)) base Ledger.Row0.debit
    Ledger.Row0.checked.2.1 Ledger.Row0.checked.1 Ledger.Row0.checked.2.2
    (fullPrice pe) (Ledger.moveOsc _ Ledger.Row0.values osc) n hn hc
#print axioms fullPrice
#print axioms good
end
end K1Next.SmoothPrices.Row0
