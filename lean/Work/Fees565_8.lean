import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees565_8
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
  ⟨64,none,(30593/119616:ℚ),(498876404464054484657/125000000000000000000000:ℚ)⟩,
  ⟨65,none,(60919/239232:ℚ),(6385617977093785947/1600000000000000000000:ℚ)⟩,
  ⟨66,none,(57/224:ℚ),(159640449427146595131/40000000000000000000000:ℚ)⟩,
  ⟨67,none,(227/896:ℚ),(1995505617822916864351/500000000000000000000000:ℚ)⟩,
  ⟨72,none,(111/448:ℚ),(1995505617706524989443/500000000000000000000000:ℚ)⟩,
  ⟨73,none,(221/896:ℚ),(7794943819040366709/1953125000000000000000:ℚ)⟩,
  ⟨74,none,(14629/59808:ℚ),(3991011235209648927823/1000000000000000000000000:ℚ)⟩,
  ⟨75,none,(58249/239232:ℚ),(3991011235121105703601/1000000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree565 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 50 := by decide +kernel
#print axioms paid
end Fees565_8
end
end K1Next.Wide
