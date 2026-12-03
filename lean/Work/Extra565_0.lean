import SharpPlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Extra565_0
abbrev r := r565
def table := plan565
def job (j : ℕ) := table.jobs[j]?.getD job565_0
theorem admissible : r.Admissible := by decide +kernel
structure Entry where
  idx : ℕ
  pick : Option (List ℕ)
  rad : ℚ
  gain : ℚ
  alpha : ℚ
def entries : List Entry := [
  ⟨45,none,(19073/59808:ℚ),(249438202247164533621/62500000000000000000000:ℚ),(97/100:ℚ)⟩,
  ⟨46,none,(3153/9968:ℚ),(997752808988626598561/250000000000000000000000:ℚ),(97/100:ℚ)⟩,
  ⟨47,none,(6217/19936:ℚ),(498876404494274353663/125000000000000000000000:ℚ),(97/100:ℚ)⟩,
  ⟨48,none,(773/2492:ℚ),(3991011235954038811259/1000000000000000000000000:ℚ),(97/100:ℚ)⟩,
  ⟨49,some [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],(18341/59808:ℚ),(1995505617976802754571/500000000000000000000000:ℚ),(97/100:ℚ)⟩,
  ⟨50,some [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],(433/1424:ℚ),(3991011235953173557117/1000000000000000000000000:ℚ),(97/100:ℚ)⟩,
  ⟨51,some [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],(18031/59808:ℚ),(997752808988153246739/250000000000000000000000:ℚ),(97/100:ℚ)⟩,
  ⟨52,some [12,13,14,15,16,17,18,19,20,21],(1485/4984:ℚ),(3991011235951572419449/1000000000000000000000000:ℚ),(97/100:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && sharpJobCheck r (job c.idx) c.pick c.rad c.gain c.alpha
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply sharpJobFees r admissible degree565 _ _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 159 := by decide +kernel
#print axioms paid
end Extra565_0
end
end K1Next.Wide
