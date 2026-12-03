import WideMoving
import OddFinal
namespace K1Next.Wide.DC565_32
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
  ⟨88,(8943/39872:ℚ),(23/565:ℚ),(771/10000:ℚ),.ge⟩,
  ⟨89,(53167/239232:ℚ),(181/4520:ℚ),(829/10000:ℚ),.ge⟩,
  ⟨90,(13225/59808:ℚ),(9/226:ℚ),(399/5000:ℚ),.ge⟩,
  ⟨91,(7519/34176:ℚ),(89/2260:ℚ),(869/10000:ℚ),.ge⟩,
  ⟨92,(26071/119616:ℚ),(22/565:ℚ),(831/10000:ℚ),.ge⟩,
  ⟨93,(51875/239232:ℚ),(35/904:ℚ),(807/10000:ℚ),.ge⟩,
  ⟨94,(2141/9968:ℚ),(43/1130:ℚ),(441/5000:ℚ),.ge⟩,
  ⟨95,(17039/79744:ℚ),(171/4520:ℚ),(17/200:ℚ),.ge⟩,
  ⟨96,(8475/39872:ℚ),(17/452:ℚ),(409/5000:ℚ),.ge⟩,
  ⟨97,(50359/239232:ℚ),(167/4520:ℚ),(883/10000:ℚ),.ge⟩,
  ⟨98,(1789/8544:ℚ),(83/2260:ℚ),(851/10000:ℚ),.ge⟩,
  ⟨99,(49601/239232:ℚ),(163/4520:ℚ),(919/10000:ℚ),.ge⟩,
  ⟨100,(24667/119616:ℚ),(81/2260:ℚ),(177/2000:ℚ),.ge⟩,
  ⟨101,(49067/239232:ℚ),(161/4520:ℚ),(853/10000:ℚ),.ge⟩,
  ⟨102,(253/1246:ℚ),(79/2260:ℚ),(93/1000:ℚ),.ge⟩,
  ⟨103,(16103/79744:ℚ),(157/4520:ℚ),(181/2000:ℚ),.ge⟩]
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
end K1Next.Wide.DC565_32
