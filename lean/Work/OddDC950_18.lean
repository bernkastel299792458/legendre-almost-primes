import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC950_18
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Ray.r
def job (j : ℕ) := Ray.terminalPlan.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
def rows : List Entry := [
  ⟨89,(13027/42720:ℚ),(19/200:ℚ),(253287/3800000:ℚ),(3319/25000:ℚ)⟩,
  ⟨90,(107/356:ℚ),(19/200:ℚ),(3239/47500:ℚ),(13143/100000:ℚ)⟩,
  ⟨91,(12733/42720:ℚ),(19/200:ℚ),(265713/3800000:ℚ),(493/4000:ℚ)⟩,
  ⟨92,(6313/21360:ℚ),(19/200:ℚ),(136153/1900000:ℚ),(7723/100000:ℚ)⟩,
  ⟨93,(12119/42720:ℚ),(87/800:ℚ),(275099/3800000:ℚ),(439/100000:ℚ)⟩,
  ⟨94,(2923/10680:ℚ),(9/80:ℚ),(66663/950000:ℚ),(61/20000:ℚ)⟩,
  ⟨95,(2237/8544:ℚ),(251/2400:ℚ),(53889/760000:ℚ),(9/100000:ℚ)⟩,
  ⟨96,(5339/21360:ℚ),(41/400:ℚ),(136119/1900000:ℚ),(1/50000:ℚ)⟩,
  ⟨97,(10091/42720:ℚ),(33/320:ℚ),(274271/3800000:ℚ),(1/50000:ℚ)⟩,
  ⟨98,(599/2670:ℚ),(29/300:ℚ),(34633/475000:ℚ),(1/50000:ℚ)⟩,
  ⟨99,(9077/42720:ℚ),(77/800:ℚ),(279857/3800000:ℚ),(1/50000:ℚ)⟩,
  ⟨100,(283/1424:ℚ),(19/200:ℚ),(28189/380000:ℚ),(1/50000:ℚ)⟩,
  ⟨101,(2661/14240:ℚ),(19/200:ℚ),(284683/3800000:ℚ),(1/50000:ℚ)⟩,
  ⟨102,(7/40:ℚ),(19/200:ℚ),(71869/950000:ℚ),(1/50000:ℚ)⟩,
  ⟨103,(6889/42720:ℚ),(19/200:ℚ),(289509/3800000:ℚ),(1/50000:ℚ)⟩,
  ⟨104,(3191/21360:ℚ),(19/200:ℚ),(146151/1900000:ℚ),(1/50000:ℚ)⟩,
  ⟨105,(1175/8544:ℚ),(19/200:ℚ),(59019/760000:ℚ),(1/50000:ℚ)⟩,
  ⟨106,(661/5340:ℚ),(19/200:ℚ),(37141/475000:ℚ),(1/50000:ℚ)⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def ok (v : Entry) := decide ((job v.idx).model=.oddTree v.lev v.cut 463181 ∧ v.ratio≤51/100) && oddDCOK r (job v.idx).block v.lev v.kappa (cap v)
theorem checked : rows.all ok=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) : OnRow r fun n => (oddSignal r n (job v.idx).block v.lev v.cut).dc (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact oddDCpaid pe r (by decide +kernel) Ray.degree _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)).2
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) (ac : OddNonzero r (job v.idx).block v.lev v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨m,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)
  exact oddOsc pe r (by decide +kernel) Ray.degree _ _ _ _ _ (of_decide_eq_true m).1 c ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.OddDC950_18
