import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC625_16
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
  ⟨27,(60611/170880:ℚ),(43/160:ℚ),(7/250:ℚ),(8037/10000:ℚ),.lcm⟩,
  ⟨28,(7523/21360:ℚ),(87/320:ℚ),(67/2500:ℚ),(7593/10000:ℚ),.lcm⟩,
  ⟨29,(59597/170880:ℚ),(11/40:ℚ),(1/40:ℚ),(1797/2500:ℚ),.lcm⟩,
  ⟨30,(1967/5696:ℚ),(89/320:ℚ),(29/1250:ℚ),(1361/2000:ℚ),.lcm⟩,
  ⟨31,(58583/170880:ℚ),(9/32:ℚ),(109/5000:ℚ),(1809/2500:ℚ),.lcm⟩,
  ⟨32,(14579/42720:ℚ),(91/320:ℚ),(53/2500:ℚ),(1707/2500:ℚ),.lcm⟩,
  ⟨33,(9657/28480:ℚ),(23/80:ℚ),(13/625:ℚ),(6237/10000:ℚ),.lcm⟩,
  ⟨34,(1799/5340:ℚ),(47/160:ℚ),(107/5000:ℚ),(6193/10000:ℚ),.ge⟩,
  ⟨35,(28597/85440:ℚ),(3/10:ℚ),(14/625:ℚ),(6113/10000:ℚ),.ge⟩,
  ⟨36,(939/2848:ℚ),(49/160:ℚ),(14/625:ℚ),(2657/5000:ℚ),.ge⟩,
  ⟨37,(28223/85440:ℚ),(5/16:ℚ),(123/5000:ℚ),(5303/10000:ℚ),.ge⟩,
  ⟨38,(7009/21360:ℚ),(51/160:ℚ),(16/625:ℚ),(5217/10000:ℚ),.ge⟩,
  ⟨39,(9283/28480:ℚ),(13/40:ℚ),(67/2500:ℚ),(911/2000:ℚ),.ge⟩,
  ⟨48,(13123/42720:ℚ),(49/160:ℚ),(183/5000:ℚ),(4983/10000:ℚ),.ge⟩,
  ⟨49,(26059/85440:ℚ),(97/320:ℚ),(189/5000:ℚ),(929/2000:ℚ),.ge⟩,
  ⟨50,(811/2670:ℚ),(3/10:ℚ),(49/1250:ℚ),(306/625:ℚ),.ge⟩]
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
end K1Next.Wide.ResDC625_16
