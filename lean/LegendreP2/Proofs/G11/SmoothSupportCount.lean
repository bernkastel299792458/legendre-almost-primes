import LegendreP2.Skeleton.SieveRosser

/-! F3. The squarefree smooth-modulus counting inequality of S8, SMOOTH_PROOF,
“正下筛的实际光滑支撑”. Abel summation supplies the integral term. -/

noncomputable section
open Finset MeasureTheory LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

private def eligible (z : ℝ) (d : ℕ) : Prop :=
  Odd d ∧ Squarefree d ∧ ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < z

private def moduli (z y : ℝ) : Finset ℕ := by
  classical
  exact (Icc 0 ⌊y⌋₊).filter (eligible z)

private lemma count_eq (z y : ℝ) :
    roughModuliCount z y = ((moduli z y).card : ℝ) := by
  classical
  unfold roughModuliCount moduli
  congr 2
  ext d
  simp only [mem_filter, mem_Icc, zero_le, true_and, eligible]
  by_cases hd : d = 0
  · subst d
    simp
  · have : 1 ≤ d := Nat.pos_of_ne_zero hd
    simp [this]

private lemma prime_subset {z : ℝ} {d : ℕ} (hd : eligible z d) :
    d.primeFactors ⊆ oddPrimes z := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  have hodd := hd.1.of_dvd_nat hdvd
  have hne : p ≠ 2 := by rintro rfl; norm_num at hodd
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hd.2.2 p hp)), hprime,
    lt_of_le_of_ne hprime.two_le (Ne.symm hne)⟩

private lemma split_log {z : ℝ} {d : ℕ} (hd : eligible z d) :
    Real.log d = ∑ p ∈ oddPrimes z, if p ∈ d.primeFactors then Real.log p else 0 := by
  classical
  have he : (oddPrimes z).filter (· ∈ d.primeFactors) = d.primeFactors := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨prime_subset hd h, h⟩⟩
  rw [← sum_filter, he, ← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero), ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd.2.1]

/-- At a fixed prime, division injects the counted multiples into the smaller support. -/
private lemma count_multiples {z y : ℝ} (hy : 0 ≤ y) (p : ℕ) (hp : p.Prime) :
    ((moduli z y).filter fun d => p ∈ d.primeFactors).card ≤ (moduli z (y / p)).card := by
  classical
  apply card_le_card_of_injOn (fun d => d / p)
  · intro d h
    obtain ⟨hd, hpd⟩ := mem_filter.mp h
    obtain ⟨hdI, he⟩ := mem_filter.mp hd
    obtain ⟨_, hdvd, hd0⟩ := Nat.mem_primeFactors.mp hpd
    have hdiv := Nat.div_dvd_of_dvd hdvd
    have hb : (d : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (mem_Icc.mp hdI).2
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ?_⟩, he.1.of_dvd_nat hdiv,
      he.2.1.squarefree_of_dvd hdiv, ?_⟩
    · rw [Nat.cast_div hdvd (by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
    · exact fun q hq => he.2.2 q (Nat.primeFactors_mono hdiv hd0 hq)
  · intro d hd e he h
    have hdvd := (Nat.mem_primeFactors.mp (mem_filter.mp hd).2).2.1
    have hedvd := (Nat.mem_primeFactors.mp (mem_filter.mp he).2).2.1
    simpa only [Nat.div_mul_cancel hdvd, Nat.div_mul_cancel hedvd] using
      congrArg (· * p) h

private lemma log_sum_le (z y : ℝ) (hy : 0 ≤ y) :
    (∑ d ∈ moduli z y, Real.log d) ≤
      ∑ p ∈ oddPrimes z, Real.log p * roughModuliCount z (y/p) := by
  classical
  calc
    _ = ∑ d ∈ moduli z y, ∑ p ∈ oddPrimes z,
        if p ∈ d.primeFactors then Real.log p else 0 :=
      sum_congr rfl fun _ hd => split_log (mem_filter.mp hd).2
    _ = _ := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hprime : p.Prime := (mem_filter.mp hp).2.1
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, count_eq]
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast hprime.one_le))
      exact_mod_cast count_multiples hy p hprime

/-- S8, SMOOTH_PROOF, “正下筛的实际光滑支撑”. -/
theorem smooth_support_count (z y : ℝ) (hy : 1 ≤ y) :
    roughModuliCount z y * Real.log y ≤
      (∑ p ∈ oddPrimes z, Real.log p * roughModuliCount z (y/p)) +
        ∫ t in (1:ℝ)..y, roughModuliCount z t / t := by
  classical
  let c : ℕ → ℝ := fun d => if eligible z d then 1 else 0
  have hc : c 0 = 0 := by simp [c, eligible]
  have hcount (x : ℝ) : ∑ d ∈ Icc 0 ⌊x⌋₊, c d = roughModuliCount z x := by
    rw [count_eq]
    simp [c, moduli]
  have hweighted : ∑ d ∈ Icc 0 ⌊y⌋₊, Real.log d * c d = ∑ d ∈ moduli z y, Real.log d := by
    simp [moduli, sum_filter, c, mul_ite]
  have hab := sum_mul_eq_sub_integral_mul₀ (f := Real.log) c hc y
    (fun x hx => Real.differentiableAt_log (by linarith [hx.1])) (by
      rw [Real.deriv_log']
      exact (continuousOn_id.inv₀ (fun x hx => by change x ≠ 0; linarith [hx.1])).integrableOn_Icc)
  rw [hweighted, hcount, ← intervalIntegral.integral_of_le hy] at hab
  simp_rw [hcount, Real.deriv_log] at hab
  have hint : (∫ t in (1:ℝ)..y, t⁻¹ * roughModuliCount z t) =
      ∫ t in (1:ℝ)..y, roughModuliCount z t / t :=
    intervalIntegral.integral_congr fun _ _ => by rw [div_eq_mul_inv, mul_comm]
  rw [hint, mul_comm] at hab
  linarith [log_sum_le z y (by linarith)]

#print axioms smooth_support_count
end LegendreP2.Proofs.G11
