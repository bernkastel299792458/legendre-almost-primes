import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees565_56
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
  ⟨116,none,(22195/119616:ℚ),(1995505476602847791429/500000000000000000000000:ℚ)⟩,
  ⟨117,none,(44347/239232:ℚ),(159640437921922486667/40000000000000000000000:ℚ)⟩,
  ⟨118,none,(2755/14952:ℚ),(997752728462255172669/250000000000000000000000:ℚ)⟩,
  ⟨119,none,(3603/19936:ℚ),(997752694165629891869/250000000000000000000000:ℚ)⟩,
  ⟨120,none,(41849/239232:ℚ),(498876301639154966017/125000000000000000000000:ℚ)⟩,
  ⟨121,none,(20791/119616:ℚ),(3991010315371948289639/1000000000000000000000000:ℚ)⟩,
  ⟨122,none,(737/4272:ℚ),(798202037446681774183/200000000000000000000000:ℚ)⟩,
  ⟨123,none,(3369/19936:ℚ),(1995504870288921663547/500000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree565 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 87 := by decide +kernel
#print axioms paid
end Fees565_56
end
end K1Next.Wide
