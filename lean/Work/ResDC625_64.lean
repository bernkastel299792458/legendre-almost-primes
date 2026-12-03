import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC625_64
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r625
def job (j : ℕ) := plan625.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  rad : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨83,(19571/85440:ℚ),(73/320:ℚ),(11/250:ℚ),(819/10000:ℚ),.ge⟩,
  ⟨84,(7775/34176:ℚ),(29/128:ℚ),(109/2500:ℚ),(817/10000:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.cut 1 ∧ v.ratio < 1) && restrictedOK r (job v.idx).block v.rad v.cut v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => restrictedDC ly r n (job v.idx).block v.rad v.cut (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact restrictedPayment pe r (by decide +kernel) degree625 _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : RestrictedNonzero v.layout r (job v.idx).block v.rad v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact restrictedOscFromAC pe r (by decide +kernel) degree625 _ _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.ResDC625_64
