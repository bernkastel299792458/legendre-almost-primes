import WideMoving
import OddFinal
namespace K1Next.Wide.DC565_64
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
  ⟨120,(41849/239232:ℚ),(25/904:ℚ),(131/1250:ℚ),.ge⟩,
  ⟨121,(20791/119616:ℚ),(123/4520:ℚ),(579/5000:ℚ),.ge⟩,
  ⟨122,(737/4272:ℚ),(31/1130:ℚ),(1107/10000:ℚ),.ge⟩,
  ⟨123,(3369/19936:ℚ),(117/4520:ℚ),(23/200:ℚ),.ge⟩,
  ⟨124,(39041/239232:ℚ),(111/4520:ℚ),(1149/10000:ℚ),.ge⟩,
  ⟨125,(19499/119616:ℚ),(11/452:ℚ),(1267/10000:ℚ),.ge⟩,
  ⟨126,(5533/34176:ℚ),(109/4520:ℚ),(1231/10000:ℚ),.ge⟩,
  ⟨127,(403/2492:ℚ),(109/4520:ℚ),(1201/10000:ℚ),.ge⟩,
  ⟨128,(3135/19936:ℚ),(103/4520:ℚ),(643/5000:ℚ),.ge⟩]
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
end K1Next.Wide.DC565_64
