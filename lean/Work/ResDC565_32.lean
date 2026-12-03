import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC565_32
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r565
def job (j : ℕ) := plan565.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  rad : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨59,(16567/59808:ℚ),(61/224:ℚ),(197/4520:ℚ),(288/625:ℚ),.ge⟩,
  ⟨60,(4103/14952:ℚ),(15/56:ℚ),(51/1130:ℚ),(639/1250:ℚ),.ge⟩,
  ⟨61,(5419/19936:ℚ),(59/224:ℚ),(53/1130:ℚ),(4639/10000:ℚ),.ge⟩,
  ⟨62,(8023/29904:ℚ),(29/112:ℚ),(109/2260:ℚ),(221/625:ℚ),.ge⟩,
  ⟨68,(30283/119616:ℚ),(113/448:ℚ),(209/4520:ℚ),(1789/10000:ℚ),.ge⟩,
  ⟨69,(60299/239232:ℚ),(225/896:ℚ),(21/452:ℚ),(733/5000:ℚ),.ge⟩,
  ⟨70,(67/267:ℚ),(1/4:ℚ),(211/4520:ℚ),(589/5000:ℚ),.ge⟩,
  ⟨71,(59765/239232:ℚ),(223/896:ℚ),(53/1130:ℚ),(931/10000:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.cut 1 ∧ v.ratio < 1) && restrictedOK r (job v.idx).block v.rad v.cut v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => restrictedDC ly r n (job v.idx).block v.rad v.cut (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact restrictedPayment pe r (by decide +kernel) degree565 _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : RestrictedNonzero v.layout r (job v.idx).block v.rad v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact restrictedOscFromAC pe r (by decide +kernel) degree565 _ _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.ResDC565_32
