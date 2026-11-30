import LegendreP2.Proofs.G25.PositiveLattice

/-! S9 §2, pointwise identification of the fixed Rosser lower tree with
an admissible bound for the true sifted quotient, including the prime 2.
Coupled with F2a, its odd-divisor terms use the step 2pd. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton
noncomputable section

private theorem mem_oddPrimes_iff {z : ℝ} {p : ℕ} :
    p ∈ oddPrimes z ↔ (p : ℝ) < z ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]

/-- On an odd positive quotient the omitted prime 2 has no effect. Both
sieves omit primes equal to the real endpoint. -/
theorem oddTreeIndicator_eq (z : ℝ) (m : ℕ) (ho : Odd m) :
    treeIndicator (oddPrimes z) m = siftIndicator m z := by
  have hm : m ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  have cond : Nat.Coprime m (∏ p ∈ oddPrimes z, p) ↔
      ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := by
    rw [Nat.coprime_prod_right_iff]
    constructor
    · intro h p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hpodd : 2 < p := by
        have := hprime.two_le
        obtain ⟨k,h⟩ := ho
        by_contra! hsmall
        have : p = 2 := by omega
        subst p
        omega
      by_contra! hlt
      exact (hprime.coprime_iff_not_dvd.mp
        (h p (mem_oddPrimes_iff.mpr ⟨hlt,hprime,hpodd⟩)).symm) hd
    · intro h p hp
      obtain ⟨hlt,hprime,_⟩ := mem_oddPrimes_iff.mp hp
      apply Nat.Coprime.symm
      apply hprime.coprime_iff_not_dvd.mpr
      intro hd
      exact hlt.not_ge (h p (Nat.mem_primeFactors.mpr ⟨hprime,hd,hm⟩))
  unfold treeIndicator siftIndicator
  simp only [cond]

theorem oddQuotient_tree_lower (rs : RosserAPI) (z : ℝ) (p m : ℕ)
    (tag : ℕ → ℝ) (Y : ℝ) :
    (if p ∣ m ∧ Odd (m/p) then fixedLower (oddPrimes z) tag Y (m/p) else 0) ≤
    (if p ∣ m then siftIndicator (m/p) z else 0) := by
  by_cases hp : p ∣ m
  · simp only [hp, true_and, ite_true]
    split
    · rename_i ho
      rw [← oddTreeIndicator_eq z (m/p) ho]
      exact (rs.pointwise _ _ _ _ (fun _ h => (mem_oddPrimes_iff.mp h).2.1)).1
    · unfold siftIndicator
      split <;> norm_num
  · simp [hp]

/-- For an odd already-marked quotient, selecting d|m/p selects exactly
the class p*d modulo 2*p*d. No coprimality between p and d is needed. -/
theorem oddClass_product (p d m : ℕ) (hp : 0 < p) (hd : 0 < d)
    (hpm : p ∣ m) (ho : Odd (m/p)) :
    oddClass (p*d) m = (if d ∣ m/p then 1 else 0) := by
  classical
  by_cases h : d ∣ m/p
  · rw [ite_eq_left h, oddClass_eq_one_iff _ _ (Nat.mul_pos hp hd)]
    obtain ⟨u,hu⟩ := h
    rw [hu, Nat.odd_mul] at ho
    obtain ⟨k,hk⟩ := ho.2
    refine ⟨k, ?_⟩
    calc
      m = p*(m/p) := (Nat.mul_div_cancel' hpm).symm
      _ = (2*k+1)*(p*d) := by rw [hu,hk]; ring
  · rw [ite_eq_right h]
    by_contra hne
    have h1 : oddClass (p*d) m = 1 := by
      unfold oddClass at *
      split <;> simp_all
    obtain ⟨k,hk⟩ := (oddClass_eq_one_iff _ _ (Nat.mul_pos hp hd)).mp h1
    apply h
    refine ⟨2*k+1, ?_⟩
    rw [hk, show (2*k+1)*(p*d) = d*(2*k+1)*p by ring, Nat.mul_div_cancel _ hp]

end
end LegendreP2.Proofs.G25
