import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees565_32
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
  ⟨92,none,(26071/119616:ℚ),(798202245017631027223/200000000000000000000000:ℚ)⟩,
  ⟨93,none,(51875/239232:ℚ),(399101122379732994869/100000000000000000000000:ℚ)⟩,
  ⟨94,none,(2141/9968:ℚ),(3991011221010085382567/1000000000000000000000000:ℚ)⟩,
  ⟨95,none,(17039/79744:ℚ),(798202243846969309853/200000000000000000000000:ℚ)⟩,
  ⟨96,none,(8475/39872:ℚ),(3991011217248735914471/1000000000000000000000000:ℚ)⟩,
  ⟨97,none,(50359/239232:ℚ),(1995505606480089968053/500000000000000000000000:ℚ)⟩,
  ⟨98,none,(1789/8544:ℚ),(3991011210228732827333/1000000000000000000000000:ℚ)⟩,
  ⟨99,none,(49601/239232:ℚ),(3991011204330791583427/1000000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree565 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 50 := by decide +kernel
#print axioms paid
end Fees565_32
end
end K1Next.Wide
