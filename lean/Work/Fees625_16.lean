import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees625_16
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
  ⟨101,none,(341/1780:ℚ),(656416318422519387053/250000000000000000000000:ℚ)⟩,
  ⟨102,none,(10823/56960:ℚ),(131283263559938247369/50000000000000000000000:ℚ)⟩,
  ⟨103,none,(16021/85440:ℚ),(1312832633097436957393/500000000000000000000000:ℚ)⟩,
  ⟨104,none,(6355/34176:ℚ),(2625665262280589089673/1000000000000000000000000:ℚ)⟩,
  ⟨105,none,(2639/14240:ℚ),(2625665260510727932611/1000000000000000000000000:ℚ)⟩,
  ⟨106,none,(31561/170880:ℚ),(2625665258613179869813/1000000000000000000000000:ℚ)⟩,
  ⟨107,none,(15727/85440:ℚ),(2625665256578732909801/1000000000000000000000000:ℚ)⟩,
  ⟨108,none,(10129/56960:ℚ),(105026609050131789681/40000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*950) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree625 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 950 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 64 := by decide +kernel
#print axioms paid
end Fees625_16
end
end K1Next.Wide
