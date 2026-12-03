import GrantRows

namespace ClosedCusp.PositiveReserve
open LegendreP2.Skeleton LegendreP2.Final LegendreP2.Proofs

def funded (r : BandRow) (c gain : ℚ) : BandRow := {r with cost:=c,grant:=r.grant+gain}

/-- Every component is valued on the unaltered physical interval and at its original sieve parameters. -/
structure Credit (r : BandRow) (gain : ℚ) (p : PositiveReceipt) : Prop where
  price : r.grant+gain ≤ p.root+p.marked-p.bad
  root : RootJob r p
  marked : MarkedJob r p
  bad : BadSquareJob r p

theorem Credit.good {r : BandRow} {gain : ℚ} {p : PositiveReceipt} (hc : Credit r gain p)
    (pe : LegendreInputs.PrimeEstimates) (ha : r.Admissible) (degree : r.DegreeOK)
    (c : ℚ) (below : c < r.grant+gain) (plan : OuterPlan) (checked : plan.check (funded r c gain)=true)
    (height : ∀ j∈plan.jobs, ∀ s∈j.block.steps, PrimeHeightJob r j s)
    (osc : ∀ j∈plan.jobs, j.model≠.pointwise → OscillationJob r j)
    (n : ℕ) (hn : 1≤n) (on : r.Contains (logX n)) : Good n := by
  unfold BandRow.Admissible at ha
  obtain ⟨a,b,d,e,f,g,i,j,k,l,m,o,q,_⟩ := ha
  exact rowBand pe (funded r c gain) ⟨a,b,d,e,f,g,i,j,k,l,m,o,q,below⟩ degree
    ⟨p,decide_eq_true hc.price,hc.root,hc.marked,hc.bad⟩ ⟨plan,checked,height,osc⟩ n hn on

#print axioms Credit.good
end ClosedCusp.PositiveReserve
