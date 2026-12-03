import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC565_0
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
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨16,(88255/239232:ℚ),(7/32:ℚ),(121/4520:ℚ),(469/2000:ℚ),.lcm⟩,
  ⟨17,(21997/59808:ℚ),(99/448:ℚ),(31/1130:ℚ),(417/2000:ℚ),.lcm⟩,
  ⟨18,(29315/79744:ℚ),(25/112:ℚ),(63/2260:ℚ),(2129/10000:ℚ),.lcm⟩,
  ⟨19,(14613/39872:ℚ),(101/448:ℚ),(25/904:ℚ),(2933/10000:ℚ),.lcm⟩,
  ⟨20,(87635/239232:ℚ),(51/224:ℚ),(63/2260:ℚ),(1639/5000:ℚ),.lcm⟩,
  ⟨21,(10921/29904:ℚ),(103/448:ℚ),(31/1130:ℚ),(4589/10000:ℚ),.lcm⟩,
  ⟨22,(12443/34176:ℚ),(13/56:ℚ),(61/2260:ℚ),(117/200:ℚ),.lcm⟩,
  ⟨23,(43529/119616:ℚ),(15/64:ℚ),(61/2260:ℚ),(6747/10000:ℚ),.lcm⟩,
  ⟨24,(86791/239232:ℚ),(53/224:ℚ),(3/113:ℚ),(7623/10000:ℚ),.lcm⟩,
  ⟨25,(7229/19936:ℚ),(107/448:ℚ),(121/4520:ℚ),(931/1250:ℚ),.lcm⟩,
  ⟨26,(28827/79744:ℚ),(27/112:ℚ),(59/2260:ℚ),(8771/10000:ℚ),.lcm⟩,
  ⟨27,(14369/39872:ℚ),(109/448:ℚ),(29/1130:ℚ),(4433/5000:ℚ),.lcm⟩,
  ⟨28,(86171/239232:ℚ),(55/224:ℚ),(117/4520:ℚ),(8381/10000:ℚ),.lcm⟩,
  ⟨29,(767/2136:ℚ),(111/448:ℚ),(23/904:ℚ),(8267/10000:ℚ),.lcm⟩,
  ⟨30,(28471/79744:ℚ),(1/4:ℚ),(11/452:ℚ),(4207/5000:ℚ),.lcm⟩,
  ⟨31,(42461/119616:ℚ),(113/448:ℚ),(21/904:ℚ),(8489/10000:ℚ),.lcm⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.cut 1 ∧ v.ratio < 1) && restrictedOK r (job v.idx).block v.rad v.cut v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => restrictedDC ly r n (job v.idx).block v.rad v.cut (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact restrictedPayment pe r (by decide +kernel) degree565 _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : RestrictedNonzero v.layout r (job v.idx).block v.rad v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact restrictedOscFromAC pe r (by decide +kernel) degree565 _ _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.ResDC565_0
