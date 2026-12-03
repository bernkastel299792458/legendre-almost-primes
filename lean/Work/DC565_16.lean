import WideMoving
import OddFinal
namespace K1Next.Wide.DC565_16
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
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨72,(111/448:ℚ),(53/1130:ℚ),(69/1000:ℚ),.ge⟩,
  ⟨73,(221/896:ℚ),(211/4520:ℚ),(173/2500:ℚ),.ge⟩,
  ⟨74,(14629/59808:ℚ),(26/565:ℚ),(379/5000:ℚ),.ge⟩,
  ⟨75,(58249/239232:ℚ),(207/4520:ℚ),(93/1250:ℚ),.ge⟩,
  ⟨76,(28991/119616:ℚ),(41/904:ℚ),(823/10000:ℚ),.ge⟩,
  ⟨77,(8213/34176:ℚ),(203/4520:ℚ),(773/10000:ℚ),.ge⟩,
  ⟨78,(7153/29904:ℚ),(101/2260:ℚ),(749/10000:ℚ),.ge⟩,
  ⟨79,(18911/79744:ℚ),(199/4520:ℚ),(397/5000:ℚ),.ge⟩,
  ⟨80,(9411/39872:ℚ),(99/2260:ℚ),(767/10000:ℚ),.ge⟩,
  ⟨81,(18733/79744:ℚ),(49/1130:ℚ),(839/10000:ℚ),.ge⟩,
  ⟨82,(13927/59808:ℚ),(97/2260:ℚ),(49/625:ℚ),.ge⟩,
  ⟨83,(55441/239232:ℚ),(193/4520:ℚ),(761/10000:ℚ),.ge⟩,
  ⟨84,(3925/17088:ℚ),(19/452:ℚ),(817/10000:ℚ),.ge⟩,
  ⟨85,(54683/239232:ℚ),(189/4520:ℚ),(787/10000:ℚ),.ge⟩,
  ⟨86,(3401/14952:ℚ),(47/1130:ℚ),(379/5000:ℚ),.ge⟩,
  ⟨87,(17975/79744:ℚ),(37/904:ℚ),(801/10000:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.rad 1 ∧ v.ratio ≤ 51/100) && dcOK r (job v.idx).block v.rad v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => squareDC ly r n (job v.idx).block v.rad (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact originalDC pe r (by decide +kernel) degree565 _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : NonzeroJob v.layout r (job v.idx).block v.rad v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact oscFromAC pe r (by decide +kernel) degree565 _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.DC565_16
