import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Primes.Bounds
import LegendreP2.Primes.Count

/-! G03, L0b §3, steps 1 and 3–6. Glue the finite endpoint and product
checks to the inclusive Dusart tail. The global prime count is unconditional. -/
namespace LegendreP2.Proofs.G03

/-- I2. The finite tiers include the cutoff; F8 handles its composite endpoint. -/
theorem endpointTiers (h : LegendreInputs.Dusart56) (f : LegendreInputs.FinitePrimeChecks) :
    LegendreInputs.endpointBudget 7 (5/2) ∧ LegendreInputs.endpointBudget 11 1 ∧
    LegendreInputs.endpointBudget 23 (21/100) := by
  have hd := dusart56_iff.mp h
  have finitePart (s c : ℝ) (ht : s = 7 ∧ c = 5/2 ∨ s = 11 ∧ c = 1) :
      finiteEndpoint s c := by
    intro x hx hT
    rw [← error_eq]
    exact f.recip x s c ht hx hT.le
  exact ⟨(endpointBudget_iff ..).mpr (Primes.endpoint7 hd (finitePart _ _ (Or.inl ⟨rfl,rfl⟩))),
    (endpointBudget_iff ..).mpr (Primes.endpoint11 hd (finitePart _ _ (Or.inr ⟨rfl,rfl⟩))),
    (endpointBudget_iff ..).mpr (Primes.endpoint23 hd)⟩

/-- I4. F8 treats the mixed finite/large dimension range as part of its tail. -/
theorem productEstimates (h : LegendreInputs.Dusart56) (f : LegendreInputs.FinitePrimeChecks)
    (corr : ∀ x : ℝ, 1 < x →
      0 ≤ Real.log (LegendreInputs.productNorm x) + (LegendreInputs.Hleft x - LegendreInputs.center x) ∧
      Real.log (LegendreInputs.productNorm x) + (LegendreInputs.Hleft x - LegendreInputs.center x) ≤
        1 / (2 * (x-1))) :
    LegendreInputs.productUpper ∧ LegendreInputs.productLower ∧
    (∀ x : ℝ, 1 < x → Real.exp (-|LegendreInputs.Hleft x - LegendreInputs.center x|) ≤
      LegendreInputs.productNorm x) ∧ LegendreInputs.dimension 463181 (100027/100000) := by
  have hd := dusart56_iff.mp h
  refine ⟨productUpper_iff.mpr (Primes.product_upper hd ?_),
    productLower_iff.mpr (Primes.product_lower hd ?_), ?_, (dimension_iff ..).mpr ?_⟩
  · intro x hx hT
    rw [← productNorm_eq]
    exact f.upper x hx hT.le
  · intro x hx hT
    rw [← productNorm_eq]
    exact f.lower x hx hT.le
  · intro x hx
    have hp := Primes.productNorm_pos hx
    rw [← productNorm_eq] at hp
    apply (Real.le_log_iff_exp_le hp).mp
    linarith only [(corr x hx).1, le_abs_self (LegendreInputs.Hleft x - LegendreInputs.center x)]
  · have hK : (100027/100000 : ℝ) = 1.00027 := by norm_num
    rw [hK]
    apply Primes.dimension463181 hd
    · intro u hu hT
      rw [← productNorm_eq]
      exact f.maxF u hu hT.le
    · intro u v hu huv hv hT
      rw [← hK, ← productNorm_eq, ← productNorm_eq]
      exact f.ratio u v hu huv hv hT.le

/-- I5. Specialize F8's unconditional counting theorem to the skeleton interface. -/
theorem globalPrimeCount (h : LegendreInputs.Dusart56) (f : LegendreInputs.FinitePrimeChecks) :
    LegendreInputs.countUpper := countUpper_iff.mpr Primes.primeCountUpper

end LegendreP2.Proofs.G03
