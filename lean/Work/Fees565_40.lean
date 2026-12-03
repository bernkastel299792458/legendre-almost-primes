import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees565_40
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
  ⟨100,none,(24667/119616:ℚ),(1995505600287151151833/500000000000000000000000:ℚ)⟩,
  ⟨101,none,(49067/239232:ℚ),(3991011196371598324873/1000000000000000000000000:ℚ)⟩,
  ⟨102,none,(253/1246:ℚ),(3991011187296811171633/1000000000000000000000000:ℚ)⟩,
  ⟨103,none,(16103/79744:ℚ),(997752795379234996201/250000000000000000000000:ℚ)⟩,
  ⟨104,none,(23909/119616:ℚ),(498876396129577192553/125000000000000000000000:ℚ)⟩,
  ⟨105,none,(6793/34176:ℚ),(399101116108770867011/100000000000000000000000:ℚ)⟩,
  ⟨106,none,(11821/59808:ℚ),(1995505576097294202923/500000000000000000000000:ℚ)⟩,
  ⟨107,none,(46793/239232:ℚ),(3991011132991909860417/1000000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree565 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 51 := by decide +kernel
#print axioms paid
end Fees565_40
end
end K1Next.Wide
