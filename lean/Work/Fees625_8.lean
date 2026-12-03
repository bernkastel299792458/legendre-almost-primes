import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees625_8
abbrev r := r625
def table := plan625
def job (j : ℕ) := table.jobs[j]?.getD job565_0
theorem admissible : r.Admissible := by decide +kernel
structure Entry where
  idx : ℕ
  pick : Option (List ℕ)
  rad : ℚ
  gain : ℚ
def entries : List Entry := [
  ⟨93,none,(4459/21360:ℚ),(1312832642436094917369/500000000000000000000000:ℚ)⟩,
  ⟨94,none,(7049/34176:ℚ),(1312832642125174353971/500000000000000000000000:ℚ)⟩,
  ⟨95,none,(17489/85440:ℚ),(328208160470489324611/125000000000000000000000:ℚ)⟩,
  ⟨96,none,(11517/56960:ℚ),(2625665282786894175831/1000000000000000000000000:ℚ)⟩,
  ⟨97,none,(8531/42720:ℚ),(1312832640748379457453/500000000000000000000000:ℚ)⟩,
  ⟨98,none,(33857/170880:ℚ),(2625665280487552910761/1000000000000000000000000:ℚ)⟩,
  ⟨99,none,(3343/17088:ℚ),(131283263923026316273/50000000000000000000000:ℚ)⟩,
  ⟨100,none,(33163/170880:ℚ),(1312832638437444199321/500000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*950) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree625 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 950 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 64 := by decide +kernel
#print axioms paid
end Fees625_8
end
end K1Next.Wide
