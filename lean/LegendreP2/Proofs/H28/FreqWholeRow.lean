import LegendreP2.Proofs.H28.FreqRowChecker
import LegendreP2.Proofs.H28.FreqOrders

/-! A row consists of an indexed block-data table and a certified
Fourier-order table. Check both against each original tagged job. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

abbrev OddTable := ℕ → Option (OddIntervalData × OddSpectrum)

def oddFeesAt (tab : OddTable) (i : ℕ) : Bool :=
  match tab i with
  | some (D,v) => (checkDensity D && checkOddInterval D v) &&
      (wholeFeeCheck D v false && wholeFeeCheck D v true)
  | none => false

private def capCheck {k : ℕ} (D : OddIntervalData) (c : MomentCertificate k) := decide
  (D.flat = (c.cap .flat:ℚ)/feeScale ∧ D.inverse = (c.cap .invRoot:ℚ)/feeScale ∧
    D.fourth = (c.cap .fourthRoot:ℚ)/feeScale)

def oddDataMatches (r : BandRow) (tab : OddTable) (indices : List ℕ)
    (orders : (k : ℕ) → Option (MomentCertificate k)) (j : BlockJob) (i : ℕ) : Bool :=
  match j.model, tab i with
  | .oddTree lev _ b, some (D,v) =>
      (decide (b = 463181 ∧ i ∈ indices) && D.rowCheck r j.block lev v) &&
        match orders v.order with
        | some c => capCheck D c
        | none => false
  | .oddTree .., none => false
  | _, _ => true

theorem checkedOddRow (r : BandRow) (p : OuterPlan) (tab : OddTable) (indices : List ℕ)
    (orders : (k : ℕ) → Option (MomentCertificate k)) (pe : LegendreInputs.PrimeEstimates)
    (rs : RosserAPI) (f : FourierAPI) (adm : r.Admissible) (deg : r.DegreeOK)
    (aligned : ∀ i : Fin p.jobs.length, oddDataMatches r tab indices orders p.jobs[i] i.val = true)
    (fees : ∀ i ∈ indices, oddFeesAt tab i = true) : TreeOscillations r p := by
  intro i lev cut B model
  have checked := aligned i
  unfold oddDataMatches at checked
  rw [model] at checked
  cases data : tab i.val with
  | none => simp [data] at checked
  | some pair =>
    obtain ⟨D,v⟩ := pair
    cases chosen : orders v.order with
    | none => simp [data,chosen] at checked
    | some c =>
      simp only [data,chosen,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨⟨first,mem⟩,frame⟩,cost⟩ := checked
      subst B
      have numeric := fees i.val mem
      simp only [oddFeesAt,data,Bool.and_eq_true] at numeric
      apply checkedOddRowBlock r p.jobs[i] lev cut v D pe rs f adm deg model frame
        numeric.1.1 numeric.1.2 numeric.2.1 numeric.2.2
      intro j
      obtain ⟨flat,inv,fourth⟩ := of_decide_eq_true cost
      have eq : D.moment j = (c.cap j:ℚ)/feeScale := by cases j <;> assumption
      simpa only [eq,Rat.cast_div,Rat.cast_natCast] using c.bound j

#print axioms checkedOddRow
end
end LegendreP2.Proofs.H28
