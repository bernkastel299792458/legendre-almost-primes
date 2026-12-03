import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees625_0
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
  ⟨85,none,(9/40:ℚ),(656416321623532485201/250000000000000000000000:ℚ)⟩,
  ⟨86,none,(143/640:ℚ),(2625665286433680036167/1000000000000000000000000:ℚ)⟩,
  ⟨87,none,(18877/85440:ℚ),(525133057262452845367/200000000000000000000000:ℚ)⟩,
  ⟨88,none,(37327/170880:ℚ),(328208160768992145191/125000000000000000000000:ℚ)⟩,
  ⟨89,none,(1853/8544:ℚ),(2625665286026521600977/1000000000000000000000000:ℚ)⟩,
  ⟨90,none,(12211/56960:ℚ),(2625665285774619933327/1000000000000000000000000:ℚ)⟩,
  ⟨91,none,(6061/28480:ℚ),(2625665285577570303613/1000000000000000000000000:ℚ)⟩,
  ⟨92,none,(35939/170880:ℚ),(2625665285181789029607/1000000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*950) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree625 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 950 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 64 := by decide +kernel
#print axioms paid
end Fees625_0
end
end K1Next.Wide
