import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees565_64
abbrev r := r565
def table := plan565
def job (j : ℕ) := table.jobs[j]?.getD job565_0
theorem admissible : r.Admissible := by decide +kernel
structure Entry where
  idx : ℕ
  pick : Option (List ℕ)
  rad : ℚ
  gain : ℚ
def entries : List Entry := [
  ⟨124,none,(39041/239232:ℚ),(1995504278462073321293/500000000000000000000000:ℚ)⟩,
  ⟨125,none,(19499/119616:ℚ),(1995504254027960874767/500000000000000000000000:ℚ)⟩,
  ⟨126,none,(5533/34176:ℚ),(1995504092011167985607/500000000000000000000000:ℚ)⟩,
  ⟨127,none,(403/2492:ℚ),(498876016044000759677/125000000000000000000000:ℚ)⟩,
  ⟨128,none,(3135/19936:ℚ),(1995503183632496911369/500000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree565 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 48 := by decide +kernel
#print axioms paid
end Fees565_64
end
end K1Next.Wide
