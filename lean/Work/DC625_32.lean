import WideMoving
import OddFinal
namespace K1Next.Wide.DC625_32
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
  ⟨109,(757/4272:ℚ),(151/5000:ℚ),(929/10000:ℚ),.ge⟩,
  ⟨110,(30013/170880:ℚ),(149/5000:ℚ),(929/10000:ℚ),.ge⟩,
  ⟨111,(14953/85440:ℚ),(37/1250:ℚ),(951/10000:ℚ),.ge⟩,
  ⟨112,(9933/56960:ℚ),(147/5000:ℚ),(979/10000:ℚ),.ge⟩,
  ⟨113,(7183/42720:ℚ),(139/5000:ℚ),(1009/10000:ℚ),.ge⟩,
  ⟨114,(5725/34176:ℚ),(69/2500:ℚ),(1033/10000:ℚ),.ge⟩,
  ⟨115,(4753/28480:ℚ),(137/5000:ℚ),(529/5000:ℚ),.ge⟩,
  ⟨116,(583/3560:ℚ),(33/1250:ℚ),(257/2500:ℚ),.ge⟩,
  ⟨117,(8919/56960:ℚ),(31/1250:ℚ),(541/5000:ℚ),.ge⟩,
  ⟨118,(2665/17088:ℚ),(123/5000:ℚ),(1109/10000:ℚ),.ge⟩]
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
end K1Next.Wide.DC625_32
