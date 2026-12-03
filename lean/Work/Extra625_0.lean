import SharpPlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Extra625_0
abbrev r := r625
def table := plan625
def job (j : ℕ) := table.jobs[j]?.getD job565_0
theorem admissible : r.Admissible := by decide +kernel
structure Entry where
  idx : ℕ
  pick : Option (List ℕ)
  rad : ℚ
  gain : ℚ
  alpha : ℚ
def entries : List Entry := [
  ⟨40,none,(13831/42720:ℚ),(2625665286812531572741/1000000000000000000000000:ℚ),(49/50:ℚ)⟩,
  ⟨41,none,(1837/5696:ℚ),(656416321703132691829/250000000000000000000000:ℚ),(49/50:ℚ)⟩,
  ⟨42,none,(3401/10680:ℚ),(1312832643406263615001/500000000000000000000000:ℚ),(49/50:ℚ)⟩,
  ⟨43,none,(27181/85440:ℚ),(1312832643406263440917/500000000000000000000000:ℚ),(49/50:ℚ)⟩,
  ⟨44,none,(4499/14240:ℚ),(10502661147250096413/4000000000000000000000:ℚ),(49/50:ℚ)⟩,
  ⟨45,none,(26567/85440:ℚ),(2625665286812514541847/1000000000000000000000000:ℚ),(49/50:ℚ)⟩,
  ⟨46,none,(1331/4272:ℚ),(1312832643406258018391/500000000000000000000000:ℚ),(49/50:ℚ)⟩,
  ⟨47,none,(99/320:ℚ),(2625665286812510268293/1000000000000000000000000:ℚ),(49/50:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*950) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && sharpJobCheck r (job c.idx) c.pick c.rad c.gain c.alpha
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply sharpJobFees r admissible degree625 _ _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 950 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 120 := by decide +kernel
#print axioms paid
end Extra625_0
end
end K1Next.Wide
