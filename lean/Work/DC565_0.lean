import WideMoving
import OddFinal
namespace K1Next.Wide.DC565_0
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
  ⟨45,(19073/59808:ℚ),(97/4520:ℚ),(2363/5000:ℚ),.ge⟩,
  ⟨46,(3153/9968:ℚ),(21/904:ℚ),(2323/5000:ℚ),.ge⟩,
  ⟨47,(6217/19936:ℚ),(109/4520:ℚ),(4789/10000:ℚ),.ge⟩,
  ⟨48,(773/2492:ℚ),(119/4520:ℚ),(23/50:ℚ),.ge⟩,
  ⟨49,(18341/59808:ℚ),(25/904:ℚ),(583/1250:ℚ),.ge⟩,
  ⟨50,(433/1424:ℚ),(133/4520:ℚ),(2309/5000:ℚ),.ge⟩,
  ⟨51,(18031/59808:ℚ),(141/4520:ℚ),(909/2000:ℚ),.ge⟩,
  ⟨52,(1485/4984:ℚ),(147/4520:ℚ),(4581/10000:ℚ),.ge⟩,
  ⟨53,(17665/59808:ℚ),(31/904:ℚ),(451/1000:ℚ),.ge⟩,
  ⟨54,(2909/9968:ℚ),(161/4520:ℚ),(571/1250:ℚ),.ge⟩,
  ⟨55,(17299/59808:ℚ),(169/4520:ℚ),(4539/10000:ℚ),.ge⟩,
  ⟨63,(8779/34176:ℚ),(5/113:ℚ),(1863/5000:ℚ),.ge⟩,
  ⟨64,(30593/119616:ℚ),(201/4520:ℚ),(69/200:ℚ),.ge⟩,
  ⟨65,(60919/239232:ℚ),(101/2260:ℚ),(313/1000:ℚ),.ge⟩,
  ⟨66,(57/224:ℚ),(41/904:ℚ),(2623/10000:ℚ),.ge⟩,
  ⟨67,(227/896:ℚ),(103/2260:ℚ),(2261/10000:ℚ),.ge⟩]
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
end K1Next.Wide.DC565_0
