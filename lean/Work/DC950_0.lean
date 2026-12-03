import WideMoving
import OddFinal
namespace K1Next.Wide.DC950_0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Ray.r
def job (j : ℕ) := Ray.terminalPlan.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  rad : ℚ
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨69,(61/320:ℚ),(59/1520:ℚ),(169/2000:ℚ),.ge⟩,
  ⟨70,(793/4272:ℚ),(3/80:ℚ),(809/10000:ℚ),.ge⟩,
  ⟨71,(15673/85440:ℚ),(7/190:ℚ),(919/10000:ℚ),.ge⟩,
  ⟨72,(2541/14240:ℚ),(27/760:ℚ),(447/5000:ℚ),.ge⟩,
  ⟨73,(15139/85440:ℚ),(67/1900:ℚ),(917/10000:ℚ),.ge⟩,
  ⟨74,(613/3560:ℚ),(129/3800:ℚ),(89/1000:ℚ),.ge⟩,
  ⟨75,(2825/17088:ℚ),(61/1900:ℚ),(411/5000:ℚ),.ge⟩,
  ⟨76,(7009/42720:ℚ),(241/7600:ℚ),(963/10000:ℚ),.ge⟩,
  ⟨77,(13831/85440:ℚ),(233/7600:ℚ),(1247/2500:ℚ),.lcm⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.rad 1 ∧ v.ratio ≤ 51/100) && dcOK r (job v.idx).block v.rad v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => squareDC ly r n (job v.idx).block v.rad (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact originalDC pe r (by decide +kernel) Ray.degree _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : NonzeroJob v.layout r (job v.idx).block v.rad v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact oscFromAC pe r (by decide +kernel) Ray.degree _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.DC950_0
