import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees565_48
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
  ⟨108,none,(23263/119616:ℚ),(798202224152285847503/200000000000000000000000:ℚ)⟩,
  ⟨109,none,(15345/79744:ℚ),(798202218870495409979/200000000000000000000000:ℚ)⟩,
  ⟨110,none,(1907/9968:ℚ),(798202215506442033387/200000000000000000000000:ℚ)⟩,
  ⟨111,none,(15167/79744:ℚ),(3991011058713947345253/1000000000000000000000000:ℚ)⟩,
  ⟨112,none,(3215/17088:ℚ),(1995505509040085954359/500000000000000000000000:ℚ)⟩,
  ⟨113,none,(44743/239232:ℚ),(3991010992199896824379/1000000000000000000000000:ℚ)⟩,
  ⟨114,none,(3725/19936:ℚ),(399101098775355695431/100000000000000000000000:ℚ)⟩,
  ⟨115,none,(14811/79744:ℚ),(1995505479135466972179/500000000000000000000000:ℚ)⟩]
def valid (c : Entry) : Bool := decide (0<c.rad ∧ 0≤c.gain ∧ c.gain*(r.tau*625) ≤ 1332/1000-12*(expPoint 20 (-(c.rad*(r.tau*r.lo))/3)).hi) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible degree565 _ _ _ _ _ fees
  obtain ⟨pos,nonneg,amt⟩ := of_decide_eq_true gain
  exact finiteSlope r c.rad c.gain 625 pos admissible (by decide +kernel) nonneg amt
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 50 := by decide +kernel
#print axioms paid
end Fees565_48
end
end K1Next.Wide
