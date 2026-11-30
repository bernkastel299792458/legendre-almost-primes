import LegendreP2.Skeleton.SieveSquare

/-! S5 LEDGER_S5 §5 and AUDIT_LCM_S5. The polynomial bound for the squarefree
ninth divisor moment, by repeated harmonic summation and Pascal's identity. -/

noncomputable section
open Finset ArithmeticFunction
namespace LegendreP2.Proofs.G14

private lemma power_increment (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (k+1 : ℝ) * (b-a) * a^k ≤ b^(k+1) - a^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih ha
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (k+1)) (sub_nonneg.mpr hab)
    push_cast
    simp only [pow_succ] at *
    nlinarith only [h₁, h₂]

private lemma log_step {a : ℝ} (ha : 0 < a) :
    1/(a+1) ≤ Real.log (a+1) - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < a+1) ha)
  rw [Real.log_div (by linarith) ha.ne', inv_div] at h
  have he : 1 - a/(a+1) = 1/(a+1) := by field_simp; ring
  rwa [he] at h

private lemma harmonic_telescoping (k N : ℕ) (y : ℝ)
    (hy : Real.log (N+1 : ℕ) ≤ y) :
    (∑ a ∈ Ioc 0 (N+1), (y - Real.log a)^k / (a : ℝ)) +
      (y - Real.log (N+1 : ℕ))^(k+1)/(k+1) ≤ y^k + y^(k+1)/(k+1) := by
  induction N with
  | zero => simp [Nat.Ioc_succ_singleton]
  | succ N ih =>
    have ha : 0 < (N+1 : ℝ) := by positivity
    have hlog := log_step ha
    have hpos : 0 ≤ 1/((N+1 : ℝ)+1) := by positivity
    push_cast at hy ⊢
    have hmono : Real.log (N+1 : ℝ) ≤ Real.log ((N+1 : ℝ)+1) := by linarith
    have hprev : Real.log (↑(N+1) : ℝ) ≤ y := by push_cast; linarith
    specialize ih hprev
    push_cast at ih
    rw [sum_Ioc_succ_top (Nat.zero_le (N+1))]
    push_cast
    have hA : 0 ≤ y - Real.log ((N+1 : ℝ)+1) := by linarith
    have hB : y - Real.log ((N+1 : ℝ)+1) ≤ y - Real.log (N+1 : ℝ) := by linarith
    have hstep := power_increment k hA hB
    have hg : 1/((N+1 : ℝ)+1) ≤
        (y - Real.log (N+1 : ℝ)) - (y - Real.log ((N+1 : ℝ)+1)) := by linarith
    have hk : 0 < (k+1 : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (pow_nonneg hA k)) hk.le
    have htail : (y - Real.log ((N+1 : ℝ)+1))^k/((N+1 : ℝ)+1) ≤
        ((y - Real.log (N+1 : ℝ))^(k+1) -
         (y - Real.log ((N+1 : ℝ)+1))^(k+1))/(k+1) := by
      apply (le_div_iff₀ hk).mpr
      simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using
        hm.trans (by simpa only [mul_assoc] using hstep)
    rw [sub_div] at htail
    rw [add_assoc]
    exact (add_le_add_right (le_sub_iff_add_le.mp htail) _).trans ih

private lemma harmonic_moment (k N : ℕ) (y : ℝ) (hy : 0 ≤ y) (hN : (N : ℝ) ≤ Real.exp y) :
    (∑ a ∈ Ioc 0 N, (y - Real.log a)^k / (a : ℝ)) ≤ y^k + y^(k+1)/(k+1) := by
  cases N with
  | zero => simp; positivity
  | succ N =>
    have h := (Real.log_le_iff_le_exp (by positivity : 0 < (↑(N+1) : ℝ))).mpr hN
    exact (le_add_of_nonneg_right (div_nonneg (pow_nonneg (sub_nonneg.mpr h) _)
      (by positivity))).trans (harmonic_telescoping k N y h)

private lemma zeta_power_prime (k p : ℕ) (hp : p.Prime) :
    (zeta ^ k) p = k := by
  induction k with
  | zero => simp [one_apply, hp.ne_one]
  | succ k ih =>
    have h1 : (zeta ^ k) 1 = 1 := isMultiplicative_zeta.pow.1
    rw [pow_succ, mul_zeta_apply, hp.divisors]
    simp [Ne.symm hp.ne_one, h1, ih, add_comm]

private lemma zeta_power_squarefree (k m : ℕ) (hm : Squarefree m) :
    (zeta ^ k) m = k^m.primeFactors.card := by
  rw [← (isMultiplicative_zeta.pow (k := k)).prod_primeFactors hm]
  calc
    _ = ∏ _p ∈ m.primeFactors, k :=
      Finset.prod_congr rfl fun p hp => zeta_power_prime k p (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

private def momentPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * (y^k / k.factorial)

private lemma harmonic_poly (n N : ℕ) (y : ℝ) (hy : 0 ≤ y) (hN : (N : ℝ) ≤ Real.exp y) :
    (∑ a ∈ Ioc 0 N, momentPoly n (y - Real.log a) / a) ≤ momentPoly (n+1) y := by
  calc
    _ = ∑ k ∈ range (n+1), ((n.choose k : ℝ)/k.factorial) *
        ∑ a ∈ Ioc 0 N, (y - Real.log a)^k / a := by
      unfold momentPoly
      simp_rw [sum_div]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    _ ≤ ∑ k ∈ range (n+1), ((n.choose k : ℝ)/k.factorial) *
        (y^k + y^(k+1)/(k+1)) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (harmonic_moment k N y hy hN) (by positivity)
    _ = momentPoly (n+1) y := by
      unfold momentPoly
      rw [Finset.sum_choose_succ_mul (fun k _ => y^k / (k.factorial : ℝ)) n, ← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private lemma divisor_prefix (n N : ℕ) (X y : ℝ) (hX : 0 ≤ X) (hy : 0 ≤ y)
    (hN : (N : ℝ) ≤ X) (hxy : X ≤ Real.exp y) :
    ((∑ m ∈ Ioc 0 N, (zeta ^ (n+1)) m : ℕ) : ℝ) ≤ X * momentPoly n y := by
  induction n generalizing N X y with
  | zero =>
    rw [show 0+1=1 by rfl, pow_one, sum_Ioc_zeta]
    simpa [momentPoly] using hN
  | succ n ih =>
    rw [pow_succ' zeta (n+1), sum_Ioc_mul_eq_sum_sum, Nat.cast_sum]
    calc
      _ = ∑ a ∈ Ioc 0 N, ((∑ m ∈ Ioc 0 (N/a), (zeta ^ (n+1)) m : ℕ) : ℝ) := by
        exact sum_congr rfl fun a ha => by rw [zeta_apply_ne (mem_Ioc.mp ha).1.ne', one_mul]
      _ ≤ ∑ a ∈ Ioc 0 N, X/a * momentPoly n (y - Real.log a) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨ha, haN⟩ := mem_Ioc.mp ha
        have hap : 0 < (a : ℝ) := by exact_mod_cast ha
        have hax : (a : ℝ) ≤ X := (by exact_mod_cast haN : (a : ℝ) ≤ N).trans hN
        have hlog := (Real.log_le_iff_le_exp hap).mpr (hax.trans hxy)
        apply ih (N/a) (X/a) (y - Real.log a) (div_nonneg hX hap.le) (sub_nonneg.mpr hlog)
        · exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right hN hap.le)
        · rw [Real.exp_sub, Real.exp_log hap]
          exact div_le_div_of_nonneg_right hxy hap.le
      _ = X * ∑ a ∈ Ioc 0 N, momentPoly n (y - Real.log a)/a := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_poly n N y hy (hN.trans hxy)) hX

/-- The eight iterated harmonic sums bounding the ninth squarefree divisor moment. -/
theorem poly_moment_bound (T : Finset ℕ) (X y : ℝ) (hX : 0 ≤ X) (hy : 0 ≤ y)
    (hxy : X ≤ Real.exp y) (hT : ∀ m ∈ T, 0 < m ∧ Squarefree m ∧ (m:ℝ) ≤ X) :
    (∑ m ∈ T, (9:ℝ)^m.primeFactors.card) ≤
    X * (∑ k ∈ range 9, (Nat.choose 8 k : ℝ)*y^k/k.factorial) := by
  have hsub : T ⊆ Ioc 0 ⌊X⌋₊ := fun m hm =>
    mem_Ioc.mpr ⟨(hT m hm).1, Nat.le_floor (hT m hm).2.2⟩
  calc
    _ = ((∑ m ∈ T, (zeta ^ 9) m : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro m hm
      rw [zeta_power_squarefree 9 m (hT m hm).2.1, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ((∑ m ∈ Ioc 0 ⌊X⌋₊, (zeta ^ 9) m : ℕ) : ℝ) := by
      exact_mod_cast sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by
      simpa [momentPoly, mul_div_assoc] using
        divisor_prefix 8 ⌊X⌋₊ X y hX hy (Nat.floor_le hX) hxy

end LegendreP2.Proofs.G14
