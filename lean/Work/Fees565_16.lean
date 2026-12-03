import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees565_16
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
  ⟨76,none,(28991/119616:ℚ),(3991011235022044869663/1000000000000000000000000:ℚ)⟩,
  ⟨77,none,(8213/34176:ℚ),(3991011234808145440213/1000000000000000000000000:ℚ)⟩,
  ⟨78,none,(7153/29904:ℚ),(997752808667977402849/250000000000000000000000:ℚ)⟩,
  ⟨79,none,(18911/79744:ℚ),(3991011234377739202203/1000000000000000000000000:ℚ)⟩,
  ⟨80,none,(9411/39872:ℚ),(3991011234190377554663/1000000000000000000000000:ℚ)⟩,
  ⟨81,none,(18733/79744:ℚ),(3991011233980760147837/1000000000000000000000000:ℚ)⟩,
  ⟨82,none,(13927/59808:ℚ),(3991011233528138844943/1000000000000000000000000:ℚ)⟩,
  ⟨83,none,(55441/239232:ℚ),(24943820207749108699/6250000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree565 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 51 := by decide +kernel
#print axioms paid
end Fees565_16
end
end K1Next.Wide
