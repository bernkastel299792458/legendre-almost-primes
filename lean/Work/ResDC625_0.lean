import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC625_0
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
  ⟨11,(64243/170880:ℚ),(7/32:ℚ),(19/625:ℚ),(2051/10000:ℚ),.lcm⟩,
  ⟨12,(7997/21360:ℚ),(71/320:ℚ),(39/1250:ℚ),(2001/10000:ℚ),.lcm⟩,
  ⟨13,(63869/170880:ℚ),(9/40:ℚ),(4/125:ℚ),(487/2500:ℚ),.lcm⟩,
  ⟨14,(10627/28480:ℚ),(73/320:ℚ),(41/1250:ℚ),(189/1000:ℚ),.lcm⟩,
  ⟨15,(12731/34176:ℚ),(37/160:ℚ),(21/625:ℚ),(1819/10000:ℚ),.lcm⟩,
  ⟨16,(15887/42720:ℚ),(15/64:ℚ),(43/1250:ℚ),(69/400:ℚ),.lcm⟩,
  ⟨17,(21147/56960:ℚ),(19/80:ℚ),(22/625:ℚ),(1591/10000:ℚ),.lcm⟩,
  ⟨18,(31427/85440:ℚ),(77/320:ℚ),(167/5000:ℚ),(4903/10000:ℚ),.lcm⟩,
  ⟨19,(20809/56960:ℚ),(39/160:ℚ),(161/5000:ℚ),(723/1000:ℚ),.lcm⟩,
  ⟨20,(259/712:ℚ),(79/320:ℚ),(79/2500:ℚ),(7769/10000:ℚ),.lcm⟩,
  ⟨21,(62053/170880:ℚ),(1/4:ℚ),(157/5000:ℚ),(8569/10000:ℚ),.lcm⟩,
  ⟨22,(30893/85440:ℚ),(81/320:ℚ),(77/2500:ℚ),(2087/2500:ℚ),.lcm⟩,
  ⟨23,(20933/56960:ℚ),(41/160:ℚ),(87/2500:ℚ),(1509/2000:ℚ),.lcm⟩,
  ⟨24,(15553/42720:ℚ),(83/320:ℚ),(33/1000:ℚ),(8177/10000:ℚ),.lcm⟩,
  ⟨25,(4119/11392:ℚ),(21/80:ℚ),(159/5000:ℚ),(1979/2500:ℚ),.lcm⟩,
  ⟨26,(30599/85440:ℚ),(17/64:ℚ),(3/100:ℚ),(1507/2000:ℚ),.lcm⟩]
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
end K1Next.Wide.ResDC625_0
