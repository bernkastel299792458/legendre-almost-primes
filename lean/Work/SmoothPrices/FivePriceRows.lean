import SmoothPrices.Restore
import SmoothPrices.Head1_0
import SmoothPrices.HeadPool18
import SmoothPrices.HeadPool36
import SmoothPrices.HeadPool54
import SmoothPrices.HeadPool72
import SmoothPrices.HeadPool90
import SmoothPrices.HeadPool108
import SmoothPrices.PointPool0
import SmoothPrices.PointPool14
import SmoothPrices.HeadPool0
import SmoothPrices.PointPool28
namespace K1Next.SmoothPrices.Row1
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly Ledger
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
private abbrev i : Fin 6 := 1
theorem atId {j : ℕ} {b : BlockJob} (eq : base.jobs[j]?=some b) : job j=b := by
  unfold job;rw [eq];rfl
def bundle (members : List ℕ) (prove : ∀pe:LegendreInputs.PrimeEstimates,∀j∈members,
    ∀s∈(job j).block.steps,PrimeHeightJob r (job j) s) : Ledger.Prices r base :=
  ⟨members,fun pe j mem b eq=>atId eq ▸ prove pe j mem⟩
theorem oldNone : (old i).all (fun j=>(Ledger.Row1.values[j]?.join).isNone)=true := by decide +kernel
def prior : Ledger.Prices r base := ⟨old i,fun pe j hj b eq=>
  previous pe hj (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp oldNone j hj)) eq⟩
def families : List (Ledger.Prices r base) := [prior,bundle Head0.slots Head0.paid,bundle Head18.slots Head18.paid,bundle Head36.slots Head36.paid,bundle Head54.slots Head54.paid,bundle Head72.slots Head72.paid,bundle Head90.slots Head90.paid,bundle Head108.slots Head108.paid,bundle Point0.slots Point0.paid,bundle Point14.slots Point14.paid]
theorem allCovered : (List.range base.jobs.length).all (fun j=>families.any (fun f=>f.slots.contains j))=true := by decide +kernel
theorem fullPrice (pe : LegendreInputs.PrimeEstimates) : ∀ b∈base.jobs,∀s∈b.block.steps, PrimeHeightJob r b s :=
  Ledger.assemble allCovered pe
theorem good (pe : LegendreInputs.PrimeEstimates) (osc : ∀(j:ℕ) (b:BlockJob),(multiPlan i).jobs[j]?=some b →
    b.model≠.pointwise → OscillationJob r b) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n :=
  Ledger.good pe r (Q4.k1Row_mem 1 (by decide)) base Ledger.Row1.debit
    Ledger.Row1.checked.2.1 Ledger.Row1.checked.1 Ledger.Row1.checked.2.2
    (fullPrice pe) (Ledger.moveOsc _ Ledger.Row1.values osc) n hn hc
#print axioms fullPrice
#print axioms good
end
end K1Next.SmoothPrices.Row1

namespace K1Next.SmoothPrices.Row2
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly Ledger
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
private abbrev i : Fin 6 := 2
theorem atId {j : ℕ} {b : BlockJob} (eq : base.jobs[j]?=some b) : job j=b := by
  unfold job;rw [eq];rfl
def bundle (members : List ℕ) (prove : ∀pe:LegendreInputs.PrimeEstimates,∀j∈members,
    ∀s∈(job j).block.steps,PrimeHeightJob r (job j) s) : Ledger.Prices r base :=
  ⟨members,fun pe j mem b eq=>atId eq ▸ prove pe j mem⟩
theorem oldNone : (old i).all (fun j=>(Ledger.Row2.values[j]?.join).isNone)=true := by decide +kernel
def prior : Ledger.Prices r base := ⟨old i,fun pe j hj b eq=>
  previous pe hj (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp oldNone j hj)) eq⟩
def families : List (Ledger.Prices r base) := [prior,bundle Head0.slots Head0.paid,bundle Head18.slots Head18.paid,bundle Head36.slots Head36.paid,bundle Head54.slots Head54.paid,bundle Head72.slots Head72.paid,bundle Head90.slots Head90.paid,bundle Head108.slots Head108.paid,bundle Point0.slots Point0.paid,bundle Point14.slots Point14.paid]
theorem allCovered : (List.range base.jobs.length).all (fun j=>families.any (fun f=>f.slots.contains j))=true := by decide +kernel
theorem fullPrice (pe : LegendreInputs.PrimeEstimates) : ∀ b∈base.jobs,∀s∈b.block.steps, PrimeHeightJob r b s :=
  Ledger.assemble allCovered pe
theorem good (pe : LegendreInputs.PrimeEstimates) (osc : ∀(j:ℕ) (b:BlockJob),(multiPlan i).jobs[j]?=some b →
    b.model≠.pointwise → OscillationJob r b) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n :=
  Ledger.good pe r (Q4.k1Row_mem 2 (by decide)) base Ledger.Row2.debit
    Ledger.Row2.checked.2.1 Ledger.Row2.checked.1 Ledger.Row2.checked.2.2
    (fullPrice pe) (Ledger.moveOsc _ Ledger.Row2.values osc) n hn hc
#print axioms fullPrice
#print axioms good
end
end K1Next.SmoothPrices.Row2

namespace K1Next.SmoothPrices.Row3
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly Ledger
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
private abbrev i : Fin 6 := 3
theorem atId {j : ℕ} {b : BlockJob} (eq : base.jobs[j]?=some b) : job j=b := by
  unfold job;rw [eq];rfl
def bundle (members : List ℕ) (prove : ∀pe:LegendreInputs.PrimeEstimates,∀j∈members,
    ∀s∈(job j).block.steps,PrimeHeightJob r (job j) s) : Ledger.Prices r base :=
  ⟨members,fun pe j mem b eq=>atId eq ▸ prove pe j mem⟩
theorem oldNone : (old i).all (fun j=>(Ledger.Row3.values[j]?.join).isNone)=true := by decide +kernel
def prior : Ledger.Prices r base := ⟨old i,fun pe j hj b eq=>
  previous pe hj (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp oldNone j hj)) eq⟩
def families : List (Ledger.Prices r base) := [prior,bundle Head0.slots Head0.paid,bundle Head18.slots Head18.paid,bundle Head36.slots Head36.paid,bundle Head54.slots Head54.paid,bundle Head72.slots Head72.paid,bundle Head90.slots Head90.paid,bundle Head108.slots Head108.paid,bundle Point0.slots Point0.paid,bundle Point14.slots Point14.paid]
theorem allCovered : (List.range base.jobs.length).all (fun j=>families.any (fun f=>f.slots.contains j))=true := by decide +kernel
theorem fullPrice (pe : LegendreInputs.PrimeEstimates) : ∀ b∈base.jobs,∀s∈b.block.steps, PrimeHeightJob r b s :=
  Ledger.assemble allCovered pe
theorem good (pe : LegendreInputs.PrimeEstimates) (osc : ∀(j:ℕ) (b:BlockJob),(multiPlan i).jobs[j]?=some b →
    b.model≠.pointwise → OscillationJob r b) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n :=
  Ledger.good pe r (Q4.k1Row_mem 3 (by decide)) base Ledger.Row3.debit
    Ledger.Row3.checked.2.1 Ledger.Row3.checked.1 Ledger.Row3.checked.2.2
    (fullPrice pe) (Ledger.moveOsc _ Ledger.Row3.values osc) n hn hc
#print axioms fullPrice
#print axioms good
end
end K1Next.SmoothPrices.Row3

namespace K1Next.SmoothPrices.Row4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly Ledger
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
private abbrev i : Fin 6 := 4
theorem atId {j : ℕ} {b : BlockJob} (eq : base.jobs[j]?=some b) : job j=b := by
  unfold job;rw [eq];rfl
def bundle (members : List ℕ) (prove : ∀pe:LegendreInputs.PrimeEstimates,∀j∈members,
    ∀s∈(job j).block.steps,PrimeHeightJob r (job j) s) : Ledger.Prices r base :=
  ⟨members,fun pe j mem b eq=>atId eq ▸ prove pe j mem⟩
theorem oldNone : (old i).all (fun j=>(Ledger.Row4.values[j]?.join).isNone)=true := by decide +kernel
def prior : Ledger.Prices r base := ⟨old i,fun pe j hj b eq=>
  previous pe hj (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp oldNone j hj)) eq⟩
def families : List (Ledger.Prices r base) := [prior,bundle Head0.slots Head0.paid,bundle Head18.slots Head18.paid,bundle Head36.slots Head36.paid,bundle Head54.slots Head54.paid,bundle Head72.slots Head72.paid,bundle Head90.slots Head90.paid,bundle Head108.slots Head108.paid,bundle Point0.slots Point0.paid,bundle Point14.slots Point14.paid]
theorem allCovered : (List.range base.jobs.length).all (fun j=>families.any (fun f=>f.slots.contains j))=true := by decide +kernel
theorem fullPrice (pe : LegendreInputs.PrimeEstimates) : ∀ b∈base.jobs,∀s∈b.block.steps, PrimeHeightJob r b s :=
  Ledger.assemble allCovered pe
theorem good (pe : LegendreInputs.PrimeEstimates) (osc : ∀(j:ℕ) (b:BlockJob),(multiPlan i).jobs[j]?=some b →
    b.model≠.pointwise → OscillationJob r b) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n :=
  Ledger.good pe r (Q4.k1Row_mem 4 (by decide)) base Ledger.Row4.debit
    Ledger.Row4.checked.2.1 Ledger.Row4.checked.1 Ledger.Row4.checked.2.2
    (fullPrice pe) (Ledger.moveOsc _ Ledger.Row4.values osc) n hn hc
#print axioms fullPrice
#print axioms good
end
end K1Next.SmoothPrices.Row4

namespace K1Next.SmoothPrices.Row5
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly Ledger
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
private abbrev i : Fin 6 := 5
theorem atId {j : ℕ} {b : BlockJob} (eq : base.jobs[j]?=some b) : job j=b := by
  unfold job;rw [eq];rfl
def bundle (members : List ℕ) (prove : ∀pe:LegendreInputs.PrimeEstimates,∀j∈members,
    ∀s∈(job j).block.steps,PrimeHeightJob r (job j) s) : Ledger.Prices r base :=
  ⟨members,fun pe j mem b eq=>atId eq ▸ prove pe j mem⟩
theorem oldNone : (old i).all (fun j=>(Ledger.Row5.values[j]?.join).isNone)=true := by decide +kernel
def prior : Ledger.Prices r base := ⟨old i,fun pe j hj b eq=>
  previous pe hj (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp oldNone j hj)) eq⟩
def families : List (Ledger.Prices r base) := [prior,bundle Head0.slots Head0.paid,bundle Head18.slots Head18.paid,bundle Head36.slots Head36.paid,bundle Head54.slots Head54.paid,bundle Head72.slots Head72.paid,bundle Head90.slots Head90.paid,bundle Head108.slots Head108.paid,bundle Point0.slots Point0.paid,bundle Point14.slots Point14.paid,bundle Point28.slots Point28.paid]
theorem allCovered : (List.range base.jobs.length).all (fun j=>families.any (fun f=>f.slots.contains j))=true := by decide +kernel
theorem fullPrice (pe : LegendreInputs.PrimeEstimates) : ∀ b∈base.jobs,∀s∈b.block.steps, PrimeHeightJob r b s :=
  Ledger.assemble allCovered pe
theorem good (pe : LegendreInputs.PrimeEstimates) (osc : ∀(j:ℕ) (b:BlockJob),(multiPlan i).jobs[j]?=some b →
    b.model≠.pointwise → OscillationJob r b) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n :=
  Ledger.good pe r (Q4.k1Row_mem 5 (by decide)) base Ledger.Row5.debit
    Ledger.Row5.checked.2.1 Ledger.Row5.checked.1 Ledger.Row5.checked.2.2
    (fullPrice pe) (Ledger.moveOsc _ Ledger.Row5.values osc) n hn hc
#print axioms fullPrice
#print axioms good
end
end K1Next.SmoothPrices.Row5
