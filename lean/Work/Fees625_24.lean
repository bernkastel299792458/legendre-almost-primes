import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees625_24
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
  ⟨109,none,(757/4272:ℚ),(1312832610942119443017/500000000000000000000000:ℚ)⟩,
  ⟨110,none,(30013/170880:ℚ),(262566520955753380259/100000000000000000000000:ℚ)⟩,
  ⟨111,none,(14953/85440:ℚ),(2625665203983959702469/1000000000000000000000000:ℚ)⟩,
  ⟨112,none,(9933/56960:ℚ),(1312832599004139620281/500000000000000000000000:ℚ)⟩,
  ⟨113,none,(7183/42720:ℚ),(656416277233717289791/250000000000000000000000:ℚ)⟩,
  ⟨114,none,(5725/34176:ℚ),(2625665096101857422411/1000000000000000000000000:ℚ)⟩,
  ⟨115,none,(4753/28480:ℚ),(2625665082343006077621/1000000000000000000000000:ℚ)⟩,
  ⟨116,none,(583/3560:ℚ),(2625664997335717996361/1000000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*950) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree625 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 950 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 71 := by decide +kernel
#print axioms paid
end Fees625_24
end
end K1Next.Wide
