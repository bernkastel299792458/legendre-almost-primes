import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC625_48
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
  ⟨67,(22427/85440:ℚ),(81/320:ℚ),(259/5000:ℚ),(343/2500:ℚ),.ge⟩,
  ⟨68,(44587/170880:ℚ),(161/640:ℚ),(261/5000:ℚ),(227/2500:ℚ),.ge⟩,
  ⟨69,(23/89:ℚ),(1/4:ℚ),(259/5000:ℚ),(199/2500:ℚ),.ge⟩,
  ⟨70,(43733/170880:ℚ),(159/640:ℚ),(51/1000:ℚ),(221/2500:ℚ),.ge⟩,
  ⟨71,(21733/85440:ℚ),(79/320:ℚ),(253/5000:ℚ),(453/5000:ℚ),.ge⟩,
  ⟨72,(43039/170880:ℚ),(157/640:ℚ),(1/20:ℚ),(433/5000:ℚ),.ge⟩,
  ⟨73,(10693/42720:ℚ),(39/160:ℚ),(31/625:ℚ),(219/2500:ℚ),.ge⟩,
  ⟨74,(2823/11392:ℚ),(31/128:ℚ),(49/1000:ℚ),(421/5000:ℚ),.ge⟩,
  ⟨75,(7013/28480:ℚ),(77/320:ℚ),(243/5000:ℚ),(843/10000:ℚ),.ge⟩,
  ⟨76,(41651/170880:ℚ),(153/640:ℚ),(239/5000:ℚ),(901/10000:ℚ),.ge⟩,
  ⟨77,(5173/21360:ℚ),(19/80:ℚ),(237/5000:ℚ),(9/100:ℚ),.ge⟩,
  ⟨78,(40957/170880:ℚ),(151/640:ℚ),(117/2500:ℚ),(849/10000:ℚ),.ge⟩,
  ⟨79,(1351/5696:ℚ),(15/64:ℚ),(23/500:ℚ),(907/10000:ℚ),.ge⟩,
  ⟨80,(13421/56960:ℚ),(149/640:ℚ),(57/1250:ℚ),(183/2000:ℚ),.ge⟩,
  ⟨81,(9959/42720:ℚ),(37/160:ℚ),(9/200:ℚ),(87/1000:ℚ),.ge⟩,
  ⟨82,(39569/170880:ℚ),(147/640:ℚ),(223/5000:ℚ),(869/10000:ℚ),.ge⟩]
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
end K1Next.Wide.ResDC625_48
