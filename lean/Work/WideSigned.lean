import WideFunds
import LegendreP2.Proofs.G28.Spectrum
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28
noncomputable section
set_option maxHeartbeats 1500000

def signedBlock (r : BandRow) (n : ℕ) (j : BlockJob) : ℝ :=
  ∑ q∈blockPrimes r n j.block, j.model.remainderAt r n q

/-- Keep the signed discrepancy as a real number without assigning a tariff
to the individual block. Rational density removes the temporary block tariff. -/
theorem signedOne (r : BandRow) (n : ℕ) (j : BlockJob) (base : 1<(r.kernel n).D)
    (mass : 0<r.unitMass n) (fit : stepsFit j.block.lo j.block.steps j.block.hi=true)
    (paid : ∀ s∈j.block.steps, j.model.paysStep r n s) :
    outerDebit r n j.block.lo j.block.hi ≤
      r.unitMass n*(j.block.steps.map (stepCost r n)).sum + signedBlock r n j := by
  let u := r.unitMass n
  let D := outerDebit r n j.block.lo j.block.hi
  let A := (j.block.steps.map (stepCost r n)).sum
  let E := signedBlock r n j
  change D ≤ u*A+E
  by_contra! high
  obtain ⟨t,lt,gt⟩ := exists_rat_btwn (div_lt_div_of_pos_right (by linarith only [high] : E<D-u*A) mass)
  let b := {j.block with oscillation:=t}
  have fee : E ≤ u*(t:ℝ) := by linarith only [(div_lt_iff₀ mass).mp lt]
  have bound := G22.assembleOuterSteps r n b base fit (j.model.remainderAt r n) paid fee
  change D ≤ u*(A+(t:ℝ)) at bound
  linarith only [(lt_div_iff₀ mass).mp gt,bound]

private theorem fitOrder (a c : ℚ) (bs : List OuterBlock) (fit : blocksFit a bs c=true) : a ≤ c := by
  induction bs generalizing a with
  | nil => exact (of_decide_eq_true fit : a=c).le
  | cons b bs ih =>
    simp only [blocksFit,Bool.and_eq_true,decide_eq_true_eq] at fit
    exact fit.1.1.2.1.le.trans (ih b.hi fit.2)

theorem signedSum (r : BandRow) (n : ℕ) (js : List BlockJob) (a c : ℚ)
    (base : 1<(r.kernel n).D) (mass : 0<r.unitMass n)
    (fit : blocksFit a (js.map BlockJob.block) c=true)
    (paid : ∀ j∈js, ∀ s∈j.block.steps, j.model.paysStep r n s) :
    outerDebit r n a c ≤ r.unitMass n*(((js.map BlockJob.block).flatMap OuterBlock.steps).map (stepCost r n)).sum +
      (js.map (signedBlock r n)).sum := by
  induction js generalizing a with
  | nil =>
    have same : a=c := of_decide_eq_true fit
    subst c
    have no (q : ℕ) : ¬(r.cut n a ≤ (q:ℝ) ∧ (q:ℝ)<r.cut n a) := fun h=>h.2.not_ge h.1
    simp [outerDebit,weightedTotal,primeBand,no]
  | cons j rest ih =>
    simp only [List.map_cons,blocksFit,Bool.and_eq_true,decide_eq_true_eq] at fit
    obtain ⟨⟨⟨rfl,lt,_⟩,mesh⟩,tail⟩ := fit
    have hd := signedOne r n j base mass mesh (paid j (by simp))
    have hr := ih j.block.hi tail (fun b hb=>paid b (List.mem_cons_of_mem j hb))
    rw [splitDebit r n base lt.le (fitOrder _ _ _ tail)]
    simp only [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,List.sum_cons]
    linarith only [hd,hr]

/-- A single signed inequality for all exterior primes suffices. Both the
chosen heights and the repartition of oscillation may differ from the ledger. -/
theorem goodFromSignedSum (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (positive : ∃ p : PositiveReceipt, PositiveRegistration r p)
    (p : OuterPlan) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n))
    (fit : blocksFit r.b p.receipt.blocks r.U=true) (last : 0≤p.lastError)
    (knots : p.knotCheck r=true) (paid : ∀ j∈p.jobs, ∀ s∈j.block.steps, j.model.paysStep r n s)
    (global : (p.jobs.map (signedBlock r n)).sum <
      r.unitMass n*((r.grant:ℝ)-(abelCharge p.lastError 0 (p.receipt.blocks.flatMap OuterBlock.steps):ℚ))) :
    Good n := by
  obtain ⟨hk,_,mass⟩ := G21.band_geometry r n hn hc ha degree
  have signed := signedSum r n p.jobs r.b r.U hk.base mass fit paid
  have abel := G22.freezeAbel p.receipt r n hk.base fit last (G22.highKnotSound pe r ha p knots n hn hc)
  have multiplied := mul_le_mul_of_nonneg_left abel mass.le
  apply goodFromDebit r ha degree positive n hn hc
  change outerDebit r n r.b r.U ≤ r.unitMass n*(((p.receipt.blocks.flatMap OuterBlock.steps).map (stepCost r n)).sum)+_ at signed
  change (p.jobs.map (signedBlock r n)).sum < r.unitMass n*((r.grant:ℝ)-(abelCharge p.receipt.lastError 0 (p.receipt.blocks.flatMap OuterBlock.steps):ℚ)) at global
  linarith only [signed,multiplied,global]

#print axioms signedOne
#print axioms signedSum
#print axioms goodFromSignedSum
end
end K1Next.Wide
