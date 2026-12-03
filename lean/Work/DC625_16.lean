import WideMoving
import OddFinal
namespace K1Next.Wide.DC625_16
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
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨93,(4459/21360:ℚ),(193/5000:ℚ),(207/2500:ℚ),.ge⟩,
  ⟨94,(7049/34176:ℚ),(189/5000:ℚ),(449/5000:ℚ),.ge⟩,
  ⟨95,(17489/85440:ℚ),(187/5000:ℚ),(56/625:ℚ),.ge⟩,
  ⟨96,(11517/56960:ℚ),(23/625:ℚ),(213/2500:ℚ),.ge⟩,
  ⟨97,(8531/42720:ℚ),(181/5000:ℚ),(81/1000:ℚ),.ge⟩,
  ⟨98,(33857/170880:ℚ),(89/2500:ℚ),(229/2500:ℚ),.ge⟩,
  ⟨99,(3343/17088:ℚ),(7/200:ℚ),(221/2500:ℚ),.ge⟩,
  ⟨100,(33163/170880:ℚ),(173/5000:ℚ),(89/1000:ℚ),.ge⟩,
  ⟨101,(341/1780:ℚ),(17/500:ℚ),(53/625:ℚ),.ge⟩,
  ⟨102,(10823/56960:ℚ),(21/625:ℚ),(423/5000:ℚ),.ge⟩,
  ⟨103,(16021/85440:ℚ),(41/1250:ℚ),(467/5000:ℚ),.ge⟩,
  ⟨104,(6355/34176:ℚ),(81/2500:ℚ),(233/2500:ℚ),.ge⟩,
  ⟨105,(2639/14240:ℚ),(81/2500:ℚ),(211/2500:ℚ),.ge⟩,
  ⟨106,(31561/170880:ℚ),(161/5000:ℚ),(887/10000:ℚ),.ge⟩,
  ⟨107,(15727/85440:ℚ),(4/125:ℚ),(937/10000:ℚ),.ge⟩,
  ⟨108,(10129/56960:ℚ),(19/625:ℚ),(227/2500:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.rad 1 ∧ v.ratio ≤ 51/100) && dcOK r (job v.idx).block v.rad v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => squareDC ly r n (job v.idx).block v.rad (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact originalDC pe r (by decide +kernel) degree625 _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : NonzeroJob v.layout r (job v.idx).block v.rad v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact oscFromAC pe r (by decide +kernel) degree625 _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.DC625_16
