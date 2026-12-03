import GrantRows

namespace ClosedCusp.HighRemainder
open LegendreP2.Skeleton LegendreP2.Proofs

def Heights (r : BandRow) (p : OuterPlan) (indices : List (ℕ×ℕ)) : Prop :=
  ∀ (atIndex : ℕ×ℕ), atIndex∈indices → ∀ (b : BlockJob) (s : AbelStep),
    p.jobs[atIndex.1]?=some b → b.block.steps[atIndex.2]?=some s → PrimeHeightJob r b s

def Osc (r : BandRow) (p : OuterPlan) (indices : List ℕ) : Prop :=
  ∀ j, j∈indices → ∀ b : BlockJob, p.jobs[j]?=some b → OscillationJob r b

structure Remaining (r : BandRow) (p : OuterPlan) (hs : List (ℕ×ℕ)) (os : List ℕ) : Prop where
  heights : ∀ j k, (j,k)∉hs → ∀ (b : BlockJob) (s : AbelStep),
    p.jobs[j]?=some b → b.block.steps[k]?=some s → PrimeHeightJob r b s
  osc : ∀ j, j∉os → ∀ b : BlockJob, p.jobs[j]?=some b → b.model≠.pointwise → OscillationJob r b

theorem finish (r : BandRow) (p : OuterPlan) (budget : ℚ) (hs : List (ℕ×ℕ)) (os : List ℕ)
    (cost : budget<r.grant ∧ p.check (GrantRows.recost r budget)=true)
    (heights : Heights r p hs) (osc : Osc r p os) (other : Remaining r p hs os) : GrantRows.RowGoal r := by
  refine ⟨budget,cost.1,p,GrantRows.register r budget p cost.2 ?_ ?_⟩
  · intro b hb s he
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp he
    by_cases h : (j,k)∈hs
    · exact heights _ h b s hj hk
    · exact other.heights _ _ h b s hj hk
  · intro b hb m
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    by_cases h : j∈os
    · exact osc _ h b hj
    · exact other.osc _ h b hj m

#print axioms finish
end ClosedCusp.HighRemainder
