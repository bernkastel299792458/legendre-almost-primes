import LowRemaining

namespace ClosedCusp.GrantRows
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final

def recost (r : BandRow) (c : ℚ) : BandRow := {r with cost := c}

theorem admissible {r : BandRow} {c : ℚ} (h : r.Admissible) (price : c<r.grant) : (recost r c).Admissible := by
  unfold BandRow.Admissible at *
  rcases h with ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,_⟩
  exact ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,price⟩

theorem positive {r : BandRow} {p : PositiveReceipt} (h : PositiveRegistration r p) (c : ℚ) :
    PositiveRegistration (recost r c) p := ⟨h.check,h.root,h.marked,h.bad⟩

/-- All individual height and oscillation proofs can continue to use the frozen row. -/
theorem register (r : BandRow) (c : ℚ) (p : OuterPlan) (fin : p.check (recost r c)=true)
    (price : ∀ j ∈ p.jobs, ∀ s ∈ j.block.steps, PrimeHeightJob r j s)
    (osc : ∀ j∈p.jobs, j.model≠.pointwise → OscillationJob r j) :
    NegativeRegistration (recost r c) p := ⟨fin,price,osc⟩

def RowGoal (r : BandRow) := ∃ c : ℚ, c < r.grant ∧ ∃ p : OuterPlan, NegativeRegistration (recost r c) p

theorem original {r : BandRow} (ha : r.Admissible) {p : OuterPlan} (ok : NegativeRegistration r p) : RowGoal r := by
  have margin := ha.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨r.cost,margin,p,?_⟩
  simpa only [show recost r r.cost=r from by cases r;rfl] using ok

theorem good (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r∈s8Rows) (neg : RowGoal r)
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n := by
  obtain ⟨c,lt,p,hp⟩ := neg
  obtain ⟨ha,hd⟩ := rowsGeometry (upperRowsChecked .s8) r hr
  obtain ⟨v,hv⟩ := s8Positive pe r hr
  exact rowBand pe (recost r c) (admissible ha lt) hd ⟨v,positive hv c⟩ ⟨p,hp⟩ n hn hc

theorem covered (pe : LegendreInputs.PrimeEstimates) (neg : ∀ r ∈ s8Rows, RowGoal r)
    (n : ℕ) (hn : 1≤n) (lo : 130≤logX n) (hi : logX n≤339) : Good n := by
  obtain ⟨r,mem,on⟩ := chainCovers (upperCoverage .s8) (logX n) (by exact_mod_cast lo)
    (by intro t ht;cases ht;exact_mod_cast hi)
  exact good pe r mem (neg r mem) n hn on

/-- The row beginning at 200 and ending at 203 is contained in the independently granted row ending at 204. -/
def coveringRows := s8Rows.eraseIdx 22

theorem marginRange (r : BandRow) (hr : r∈s8Rows) :
    (0.00120338:ℚ) ≤ r.grant-r.cost ∧ r.grant-r.cost ≤ (0.04264704:ℚ) := by
  have v : s8Rows.all (fun v=>decide ((0.00120338:ℚ) ≤ v.grant-v.cost ∧ v.grant-v.cost ≤ (0.04264704:ℚ))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp v r hr)

theorem coverage : chainCheck coveringRows 130 (some 339)=true := by decide +kernel
theorem genuineCount : coveringRows.length=53 := by decide +kernel

theorem covered53 (pe : LegendreInputs.PrimeEstimates) (neg : ∀ r∈coveringRows, RowGoal r)
    (n : ℕ) (hn : 1≤n) (lo : 130≤logX n) (hi : logX n≤339) : Good n := by
  obtain ⟨r,mem,on⟩ := chainCovers coverage (logX n) (by exact_mod_cast lo) (by intro t ht;cases ht;exact_mod_cast hi)
  exact good pe r (List.mem_of_mem_eraseIdx mem) (neg r mem) n hn on

#print axioms register
#print axioms covered
#print axioms covered53
#print axioms marginRange
end ClosedCusp.GrantRows
