import MultiRemaining
import WideFunds
namespace K1Next.SmoothPrices.Ledger
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly
noncomputable section

abbrev Heights := List (Option (List ℚ))
def editStep (values : List ℚ) (k : ℕ) (s : AbelStep) :=
  {s with height:=values[k]?.getD s.height}
def editJob (values : Heights) (j : ℕ) (b : BlockJob) : BlockJob :=
  match values[j]?.join with
  | none => b
  | some xs => {b with block:={b.block with steps:=b.block.steps.mapIdx (editStep xs)}}
def plan (base : OuterPlan) (values : Heights) : OuterPlan :=
  {base with jobs:=base.jobs.mapIdx (editJob values)}
theorem osc {r : BandRow} (values : Heights) (j : ℕ) (b : BlockJob) :
    OscillationJob r (editJob values j b) ↔ OscillationJob r b := by
  unfold editJob
  split <;> rfl
theorem model (values : Heights) (j : ℕ) (b : BlockJob) :
    (editJob values j b).model=b.model := by unfold editJob;split <;> rfl
theorem atJob (base : OuterPlan) (values : Heights) (j : ℕ) :
    (plan base values).jobs[j]?=base.jobs[j]?.map (editJob values j) := List.getElem?_mapIdx

theorem good (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r∈k1Rows)
    (p : OuterPlan) (debit : ℚ)
    (adm' : ({r with cost:=debit} : BandRow).Admissible)
    (ch : p.check {r with cost:=debit}=true) (lt : debit<r.grant)
    (price : ∀b∈p.jobs,∀s∈b.block.steps, PrimeHeightJob r b s)
    (vib : ∀b∈p.jobs,b.model≠.pointwise → OscillationJob r b)
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n := by
  let rr := {r with cost:=debit}
  have reg : NegativeRegistration rr p := ⟨ch,price,vib⟩
  have pos := k1Positive pe (Q3.k1Pos pe) r hr
  obtain ⟨ha,hd⟩ := rowsGeometry k1RowsChecked r hr
  obtain ⟨hk,_,mass⟩ := G21.band_geometry r n hn hc ha hd
  apply K1Next.Wide.goodFromDebit r ha hd pos n hn hc
  have neg := LegendreP2.Assembly.upperNegativeReceipts pe rr adm' p reg n hn hc hk.base mass.le
  exact neg.trans_lt (mul_lt_mul_of_pos_left (Rat.cast_lt.mpr lt) mass)
#print axioms good
end
end K1Next.SmoothPrices.Ledger
