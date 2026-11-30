import LegendreP2.Proofs.G22.OuterSums

/-! S9 PROOF §§1,5 and S1 WEIGHTS (4a). L8 sums singleton charges over
half-open prime intervals. The same summation identity is used for the
signed remainder in T1b (S5 ASSEMBLY §§1–2). -/

open LegendreP2.Skeleton LegendreInputs Finset
namespace LegendreP2.Proofs.G22

/-- Prefix differences assign a prime at a shared endpoint to the cell
starting there. The summand may have either sign. -/
private theorem sum_cell (f : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    (∑ q ∈ (primesLT y).filter (fun q : ℕ => x ≤ (q : ℝ)), f q) =
      (∑ q ∈ primesLT y, f q) - ∑ q ∈ primesLT x, f q := by
  have hsub : primesLT x ⊆ primesLT y := by
    intro q hq
    obtain ⟨hp, hx⟩ := mem_primesLT_iff.mp hq
    exact mem_primesLT_iff.mpr ⟨hp, hx.trans_le hxy⟩
  have heq : (primesLT y).filter (fun q : ℕ => x ≤ (q : ℝ)) =
      primesLT y \ primesLT x := by
    ext q
    simp only [mem_filter, mem_sdiff, mem_primesLT_iff]
    constructor
    · rintro ⟨hy, hx⟩
      exact ⟨hy, fun h => hx.not_gt h.2⟩
    · rintro ⟨hy, hx⟩
      exact ⟨hy, le_of_not_gt (fun h => hx ⟨hy.1, h⟩)⟩
  rw [heq, sum_sdiff_eq_sub hsub]

/-- A single height pays the weighted reciprocal-prime sum in its cell. -/
private theorem pay_step (r : BandRow) (n : ℕ) (s : AbelStep) (E : ℕ → ℝ)
    (hcut : r.cut n s.lo ≤ r.cut n s.hi)
    (hpay : ∀ q ∈ primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q : ℝ) →
      outerCharge r n q ≤ r.unitMass n * s.height / q + E q) :
    (∑ q ∈ primesLT (r.cut n s.hi), (outerCharge r n q - E q)) -
      (∑ q ∈ primesLT (r.cut n s.lo), (outerCharge r n q - E q)) ≤
      r.unitMass n * stepCost r n s := by
  rw [← sum_cell _ hcut]
  calc
    _ ≤ ∑ q ∈ (primesLT (r.cut n s.hi)).filter (fun q : ℕ => r.cut n s.lo ≤ (q : ℝ)),
          (r.unitMass n * s.height) * (q : ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp, hlow⟩ := mem_filter.mp hq
      simpa [div_eq_mul_inv] using (sub_le_iff_le_add.mpr (hpay q hp hlow))
    _ = _ := by
      rw [← mul_sum, sum_cell _ hcut, mul_assoc]
      rfl

/-- Telescoping the strict prefixes keeps every signed remainder on its
original prime, including primes at common endpoints. -/
private theorem pay_steps (r : BandRow) (n : ℕ) (base : 1 < (r.kernel n).D)
    (E : ℕ → ℝ) (a z : ℚ) (ss : List AbelStep) (hf : stepsFit a ss z = true)
    (hpay : ∀ s ∈ ss, ∀ q ∈ primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q : ℝ) →
      outerCharge r n q ≤ r.unitMass n * s.height / q + E q) :
    r.cut n a ≤ r.cut n z ∧
      (∑ q ∈ primesLT (r.cut n z), (outerCharge r n q - E q)) -
        (∑ q ∈ primesLT (r.cut n a), (outerCharge r n q - E q)) ≤
          r.unitMass n * (ss.map (stepCost r n)).sum := by
  induction ss generalizing a with
  | nil =>
    have heq : a = z := of_decide_eq_true hf
    simp [heq]
  | cons s tail ih =>
    simp only [stepsFit, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨ha, _, hlt, _, _⟩, htail⟩ := hf
    subst a
    have hcut : r.cut n s.lo ≤ r.cut n s.hi :=
      Real.rpow_le_rpow_of_exponent_le base.le (Rat.cast_le.mpr hlt.le)
    obtain ⟨ht, htailPay⟩ := ih s.hi htail (fun t ht => hpay t (List.mem_cons_of_mem _ ht))
    have hhead := pay_step r n s E hcut (hpay s (List.mem_cons_self ..))
    refine ⟨hcut.trans ht, ?_⟩
    simp only [List.map_cons, List.sum_cons, mul_add]
    linarith only [hhead, htailPay]

/-- Sum the signed per-prime inequalities, then pay the remainder exactly
once for the entire block. Taking the remainder to be zero gives L8. -/
theorem assembleOuterSteps (r : BandRow) (n : ℕ) (b : OuterBlock)
    (base : 1 < (r.kernel n).D) (hf : stepsFit b.lo b.steps b.hi = true) (E : ℕ → ℝ)
    (hpay : ∀ s ∈ b.steps, ∀ q ∈ primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q : ℝ) →
      outerCharge r n q ≤ r.unitMass n * s.height / q + E q)
    (hosc : (∑ q ∈ (primesLT (r.cut n b.hi)).filter (fun q : ℕ => r.cut n b.lo ≤ (q : ℝ)),
      E q) ≤ r.unitMass n * b.oscillation) : b.Sound r n := by
  obtain ⟨hcut, hbound⟩ := pay_steps r n base E b.lo b.hi b.steps hf hpay
  rw [← sum_cell _ hcut, sum_sub_distrib] at hbound
  unfold OuterBlock.Sound
  rw [outerDebit_eq_sum, mul_add]
  linarith only [hbound, hosc]

theorem block_of_singletons (r : BandRow) (n : ℕ) (b : OuterBlock)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (hf : stepsFit b.lo b.steps b.hi = true) (hfee : 0 ≤ b.oscillation)
    (hs : ∀ s ∈ b.steps, singletonPaid r n s) : b.Sound r n := by
  apply assembleOuterSteps r n b base hf (fun _ => 0)
  · intro s hmem q hprime hlower
    simpa using hs s hmem q hprime hlower
  · simpa using mul_nonneg mass (Rat.cast_nonneg.mpr hfee : (0 : ℝ) ≤ b.oscillation)

end LegendreP2.Proofs.G22
