import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

namespace Fees950_0
abbrev r := Ray.r
def table := Ray.terminalPlan
def job (j : ℕ) := table.jobs[j]?.getD job565_0
theorem admissible : r.Admissible := by decide +kernel
structure Entry where
  idx : ℕ
  pick : Option (List ℕ)
  rad : ℚ
  gain : ℚ
def entries : List Entry := [
  ⟨69,none,(61/320:ℚ),(0/1:ℚ)⟩,
  ⟨70,none,(793/4272:ℚ),(0/1:ℚ)⟩,
  ⟨71,none,(15673/85440:ℚ),(0/1:ℚ)⟩,
  ⟨72,none,(2541/14240:ℚ),(0/1:ℚ)⟩,
  ⟨73,none,(15139/85440:ℚ),(0/1:ℚ)⟩,
  ⟨74,none,(613/3560:ℚ),(0/1:ℚ)⟩,
  ⟨75,none,(2825/17088:ℚ),(0/1:ℚ)⟩,
  ⟨76,none,(7009/42720:ℚ),(0/1:ℚ)⟩,
  ⟨77,none,(13831/85440:ℚ),(0/1:ℚ)⟩]
def valid (c : Entry) : Bool := decide (c.gain=0 ∧ 0<c.rad) && jobCheck r (job c.idx) c.pick c.rad c.gain
theorem checked : entries.all valid = true := by decide +kernel
theorem paid (c : Entry) (hc : c∈entries) : ∀ s∈partSteps (job c.idx) c.pick, PrimeHeightJob r (job c.idx) s := by
  obtain ⟨gain,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c hc)
  apply jobFees r admissible Ray.degree _ _ _ _ _ fees
  obtain ⟨zero,pos⟩ := of_decide_eq_true gain
  rw [zero]
  exact baselineSlope r c.rad pos admissible
theorem priceCount : (entries.map (fun c => (partSteps (job c.idx) c.pick).length)).sum = 135 := by decide +kernel
#print axioms paid
end Fees950_0
end
end K1Next.Wide
