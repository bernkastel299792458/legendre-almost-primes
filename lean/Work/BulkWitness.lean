import WideFunds
import BulkPrice
namespace K1Next.Wide
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000

theorem bulkPrefix {l : List BlockJob} {k : ℕ} {b : BlockJob} (hb : b∈l.take k) :
    ∃ j<k, l[j]?=some b := by
  obtain ⟨j,hj,atj⟩ := List.mem_iff_getElem.mp hb
  refine ⟨j,lt_of_lt_of_le hj (List.length_take_le k l),List.getElem?_eq_some_iff.mpr ⟨?_,?_⟩⟩
  · exact lt_of_lt_of_le hj (List.length_take_le' ..)
  · simpa only [List.getElem_take] using atj

theorem bulkSuffix {l : List BlockJob} {k : ℕ} {b : BlockJob} (hb : b∈l.drop k) :
    ∃ j, k≤j ∧ l[j]?=some b := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  exact ⟨k+j,by omega,by simpa only [List.getElem?_drop] using hj⟩

theorem bulkWitness (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r∈k1Rows)
    (orig alt : OuterPlan) (k tail : ℕ) (block : BlockJob) (debit : ℚ)
    (adm' : ({r with cost:=debit} : BandRow).Admissible)
    (ch : ({alt with jobs:=((orig.jobs.take k)++[block])++alt.jobs.drop tail} : OuterPlan).check {r with cost:=debit}=true)
    (lt : debit<r.grant)
    (paid : (∀s∈block.block.steps,PrimeHeightJob r block s) ∧ OscillationJob r block)
    (suffix : ∀ j, tail≤j → ∀ b, alt.jobs[j]?=some b →
      (∀s∈b.block.steps,PrimeHeightJob r b s) ∧ OscillationJob r b)
    (hprice : ∀j<k, ∀b, orig.jobs[j]?=some b → ∀s∈b.block.steps,PrimeHeightJob r b s)
    (hosc : ∀j<k, ∀b, orig.jobs[j]?=some b → b.model≠.pointwise → OscillationJob r b)
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n := by
  let rr := {r with cost:=debit}
  let p := {alt with jobs:=((orig.jobs.take k)++[block])++alt.jobs.drop tail}
  have reg : NegativeRegistration rr p := by
    refine ⟨ch,?_,?_⟩
    · intro b hb s hs
      rcases List.mem_append.mp hb with left | fin
      · rcases List.mem_append.mp left with head | single
        · obtain ⟨j,lt,hj⟩ := bulkPrefix head
          exact hprice j lt b hj s hs
        · obtain rfl := List.mem_singleton.mp single
          exact paid.1 s hs
      · obtain ⟨j,ge,hj⟩ := bulkSuffix fin
        exact (suffix j ge b hj).1 s hs
    · intro b hb model
      rcases List.mem_append.mp hb with left | fin
      · rcases List.mem_append.mp left with head | single
        · obtain ⟨j,lt,hj⟩ := bulkPrefix head
          exact hosc j lt b hj model
        · obtain rfl := List.mem_singleton.mp single
          exact paid.2
      · obtain ⟨j,ge,hj⟩ := bulkSuffix fin
        exact (suffix j ge b hj).2
  have pos := k1Positive pe (Q3.k1Pos pe) r hr
  obtain ⟨ha,hd⟩ := rowsGeometry k1RowsChecked r hr
  obtain ⟨hk,_,mass⟩ := G21.band_geometry r n hn hc ha hd
  apply goodFromDebit r ha hd pos n hn hc
  have neg := Assembly.upperNegativeReceipts pe rr adm' p reg n hn hc hk.base mass.le
  exact neg.trans_lt (mul_lt_mul_of_pos_left (Rat.cast_lt.mpr lt) mass)

#print axioms bulkWitness
end
end K1Next.Wide
