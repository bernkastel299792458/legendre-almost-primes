import MarkRegister
namespace K1Next.Wide.Prices
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
def job (p : OuterPlan) (i : ℕ) := p.jobs[i]?.getD job565_0
structure Ticket (r : BandRow) (p : OuterPlan) where
  idx : ℕ
  pick : Option (List ℕ)
  paid : LegendreInputs.PrimeEstimates → ∀ s∈partSteps (job p idx) pick, PrimeHeightJob r (job p idx) s

def accepts (pick : Option (List ℕ)) (k : ℕ) := match pick with
  | none => true
  | some ks => ks.contains k

def covered {r : BandRow} {p : OuterPlan} (xs : List (Ticket r p)) (j k : ℕ) : Bool :=
  xs.any fun v => decide (v.idx=j) && accepts v.pick k

def all {r : BandRow} {p : OuterPlan} (xs : List (Ticket r p)) (N : ℕ) : Bool :=
  (List.range N).all fun j => (List.range (job p j).block.steps.length).all (covered xs j)

theorem paid {r : BandRow} {p : OuterPlan} {xs : List (Ticket r p)} {N : ℕ}
    (ok : all xs N=true) (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : j<N)
    (b : BlockJob) (idx : p.jobs[j]?=some b) (s : AbelStep) (hs : s∈b.block.steps) :
    PrimeHeightJob r b s := by
  have eq : job p j=b := by unfold job; rw [idx];rfl
  obtain ⟨k,kk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp kk
  rw [←eq] at hs kk bound ⊢
  have row := List.all_eq_true.mp ok j (List.mem_range.mpr low)
  have found := List.all_eq_true.mp row k (List.mem_range.mpr bound)
  obtain ⟨v,mem,cert⟩ := List.any_eq_true.mp found
  obtain ⟨atj,atK⟩ := Bool.and_eq_true_iff.mp cert
  obtain rfl := of_decide_eq_true atj
  apply v.paid pe s
  cases e : v.pick with
  | none => simpa only [e,partSteps] using hs
  | some ks =>
    have member : k∈ks := by simpa only [e,accepts,List.contains_iff_mem] using atK
    rw [partSteps]
    exact List.mem_filterMap.mpr ⟨k,member,kk⟩
#print axioms paid
end
end K1Next.Wide.Prices


