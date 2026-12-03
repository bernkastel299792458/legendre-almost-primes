import WideMoving
import OddFinal
namespace K1Next.Wide.DC565_48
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
  ⟨104,(23909/119616:ℚ),(77/2260:ℚ),(123/1250:ℚ),.ge⟩,
  ⟨105,(6793/34176:ℚ),(153/4520:ℚ),(237/2500:ℚ),.ge⟩,
  ⟨106,(11821/59808:ℚ),(19/565:ℚ),(457/5000:ℚ),.ge⟩,
  ⟨107,(46793/239232:ℚ),(149/4520:ℚ),(247/2500:ℚ),.ge⟩,
  ⟨108,(23263/119616:ℚ),(37/1130:ℚ),(119/1250:ℚ),.ge⟩,
  ⟨109,(15345/79744:ℚ),(29/904:ℚ),(103/1000:ℚ),.ge⟩,
  ⟨110,(1907/9968:ℚ),(18/565:ℚ),(497/5000:ℚ),.ge⟩,
  ⟨111,(15167/79744:ℚ),(143/4520:ℚ),(479/5000:ℚ),.ge⟩,
  ⟨112,(3215/17088:ℚ),(7/226:ℚ),(211/2000:ℚ),.ge⟩,
  ⟨113,(44743/239232:ℚ),(139/4520:ℚ),(1027/10000:ℚ),.ge⟩,
  ⟨114,(3725/19936:ℚ),(139/4520:ℚ),(1/10:ℚ),.ge⟩,
  ⟨115,(14811/79744:ℚ),(69/2260:ℚ),(241/2500:ℚ),.ge⟩,
  ⟨116,(22195/119616:ℚ),(137/4520:ℚ),(1063/10000:ℚ),.ge⟩,
  ⟨117,(44347/239232:ℚ),(137/4520:ℚ),(517/5000:ℚ),.ge⟩,
  ⟨118,(2755/14952:ℚ),(17/565:ℚ),(997/10000:ℚ),.ge⟩,
  ⟨119,(3603/19936:ℚ),(131/4520:ℚ),(261/2500:ℚ),.ge⟩]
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
end K1Next.Wide.DC565_48
