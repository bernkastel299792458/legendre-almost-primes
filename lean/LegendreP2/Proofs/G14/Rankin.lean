import Mathlib

/-! S5 AUDIT_LCM_S5, Euler product estimate for the Rankin branch of G4c. -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.G14

private theorem zeta_bound (s : ℝ) (hs : 1 < s) :
    (∑' n : ℕ, (n : ℝ)^(-s)) ≤ 1 + 1/(s-1) := by
  have hn : -s < -1 := by linarith
  have ha : AntitoneOn (fun x : ℝ => x^(-s)) (Set.Ici (1:ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ha) hab (by linarith)
  have hsum := Real.summable_nat_rpow.mpr hn
  have hh := AntitoneOn.tsum_comp_add_le_integral 1 (f := fun x : ℝ => x^(-s))
    (by simpa using ha) (by simpa using integrableOn_Ioi_rpow_of_lt hn zero_lt_one)
    (fun x hx => Real.rpow_nonneg (by exact le_of_lt (lt_trans (by norm_num) hx)) _)
  simp only [Nat.cast_one, integral_Ioi_rpow_of_lt hn zero_lt_one, Real.one_rpow] at hh
  rw [show -s+1 = -(s-1) by ring, neg_div_neg_eq] at hh
  have hhead : ∑ n ∈ range 2, (n : ℝ)^(-s) = 1 := by
    simp [Finset.sum_range_succ, Real.zero_rpow (show -s ≠ 0 by linarith)]
  rw [← hsum.sum_add_tsum_nat_add 2, hhead]
  exact add_le_add_right hh 1

private theorem geometric_bound (N : ℕ) (s : ℝ) (hs : 1 < s) :
    (∏ p ∈ (range N).filter Nat.Prime, (1 - (p:ℝ)^(-s))⁻¹) ≤ 1+1/(s-1) := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)^(-s)
    map_one' := by simp
    map_mul' := by intro a b; simp [Real.mul_rpow] }
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  change (∏ p ∈ (range N).filter Nat.Prime, (1 - f p)⁻¹) ≤ _
  rw [EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hf]
  exact (hf.tsum_subtype_le f _ (fun n => Real.rpow_nonneg n.cast_nonneg _)).trans (zeta_bound s hs)

private theorem correction_le_one (z : ℝ) (hz : 0 ≤ z) (hz' : z < 1) :
    (1+8*z)*(1-z)^8 ≤ 1 := by
  have h := one_add_mul_le_pow (show -2 ≤ z by linarith) 8
  norm_num only [Nat.cast_ofNat] at h
  calc
    _ ≤ (1+z)^8*(1-z)^8 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((1+z)*(1-z))^8 := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg z])

private theorem linear_euler_bound (N : ℕ) (hN : 98 ≤ N) (s : ℝ) (hs : 1 < s) :
    (∏ p ∈ (range N).filter Nat.Prime, (1+8*(p:ℝ)^(-s))) ≤
    (1+1/(s-1))^8 * ∏ p ∈ (range 98).filter Nat.Prime,
      (1+8*(p:ℝ)^(-s))*(1-(p:ℝ)^(-s))^8 := by
  let P := (range N).filter Nat.Prime
  let Q := (range 98).filter Nat.Prime
  let z := fun p : ℕ => (p:ℝ)^(-s)
  have hsub : Q ⊆ P := filter_subset_filter _ (range_mono hN)
  have hpos (p : ℕ) : 0 ≤ z p := Real.rpow_nonneg p.cast_nonneg _
  have hlt (p : ℕ) (hp : p ∈ P) : z p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (mem_filter.mp hp).2.one_lt) (by linarith)
  have hzeta : (∏ p ∈ P, (1-z p)⁻¹)^8 ≤ (1+1/(s-1))^8 :=
    pow_le_pow_left₀ (prod_nonneg (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (hlt p hp).le)))
      (geometric_bound N s hs) 8
  have hc (p : ℕ) (hp : p ∈ P) : 0 ≤ (1+8*z p)*(1-z p)^8 :=
    mul_nonneg (by have := hpos p; linarith) (by positivity)
  have hcorr := prod_le_prod_of_subset_of_le_one₀ hsub hc
    (fun p hp _ => correction_le_one _ (hpos p) (hlt p hp))
  calc
    _ = (∏ p ∈ P, (1-z p)⁻¹)^8 * ∏ p ∈ P, (1+8*z p)*(1-z p)^8 := by
      rw [← prod_pow, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have hp' := (sub_pos.mpr (hlt p hp)).ne'
      change 1+8*z p = _
      field_simp [hp']
    _ ≤ _ := mul_le_mul hzeta hcorr (prod_nonneg hc) (by positivity)

/-- When the product of a set of primes divides a member of the box, the number
of such members is at most X/d. Rankin's trick changes d⁻¹ to exp(8)d⁻ˢ. -/
private theorem subset_count_bound (T : Finset ℕ) (X y : ℝ) (hX : 0 ≤ X) (hy : 0 < y)
    (hxy : X ≤ Real.exp y) (hT : ∀ m ∈ T, 0 < m ∧ (m:ℝ) ≤ X)
    (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    ((T.filter (fun m => U ⊆ m.primeFactors)).card : ℝ) ≤
      X * Real.exp 8 * (∏ p ∈ U, (p:ℝ)^(-(1+8/y))) := by
  classical
  let d := ∏ p ∈ U, p
  have hd : 0 < d := Finset.prod_pos (fun p hp => (hU p hp).pos)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hdiv (m : ℕ) (hm : U ⊆ m.primeFactors) : d ∣ m :=
    (Finset.prod_dvd_prod_of_subset U m.primeFactors id hm).trans m.prod_primeFactors_dvd
  have hproducts : (∏ p ∈ U, (p:ℝ)^(-(1+8/y))) = (d:ℝ)^(-(1+8/y)) := by
    dsimp [d]
    rw [Nat.cast_prod, Real.finsetProd_rpow U _ (fun p _ => p.cast_nonneg)]
  rw [hproducts]
  by_cases h : (T.filter (fun m => U ⊆ m.primeFactors)).Nonempty
  · obtain ⟨m, hm⟩ := h
    obtain ⟨hm, hUm⟩ := mem_filter.mp hm
    have hdx : (d:ℝ) ≤ X := (Nat.cast_le.mpr (Nat.le_of_dvd (hT m hm).1 (hdiv m hUm))).trans
      (hT m hm).2
    have hsub : T.filter (fun m => U ⊆ m.primeFactors) ⊆
        (range (⌊X⌋₊+1)).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
      intro a ha
      obtain ⟨ha, hUa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hT a ha).2)),
        (hT a ha).1.ne', hdiv a hUa⟩
    have hc := card_le_card hsub
    rw [Nat.card_multiples'] at hc
    have hpow : (d:ℝ)^(8/y) ≤ Real.exp 8 := by
      calc
        _ ≤ (Real.exp y)^(8/y) := Real.rpow_le_rpow hd'.le (hdx.trans hxy) (by positivity)
        _ = _ := by rw [← Real.exp_mul]; congr 1; field_simp
    have hfactor : (d:ℝ)⁻¹ = (d:ℝ)^(8/y) * (d:ℝ)^(-(1+8/y)) := by
      rw [← Real.rpow_add hd', show 8/y + -(1+8/y) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    calc
      _ ≤ ((⌊X⌋₊ / d : ℕ):ℝ) := by exact_mod_cast hc
      _ ≤ (⌊X⌋₊:ℝ) / d := Nat.cast_div_le
      _ ≤ X/d := div_le_div_of_nonneg_right (Nat.floor_le hX) hd'.le
      _ = X * ((d:ℝ)^(8/y) * (d:ℝ)^(-(1+8/y))) := by rw [← hfactor, div_eq_mul_inv]
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

/-- S5 AUDIT_LCM_S5, Rankin estimate with the Euler corrections through 97.
Expand 9^ω by all subsets of the prime support before counting the multiples. -/
theorem rankin_moment (T : Finset ℕ) (X y : ℝ) (hX : 0 ≤ X) (hy : 0 < y)
    (hxy : X ≤ Real.exp y) (hT : ∀ m ∈ T, 0 < m ∧ Squarefree m ∧ (m:ℝ) ≤ X) :
    let s := 1+8/y
    (∑ m ∈ T, (9:ℝ)^m.primeFactors.card) ≤ X * (Real.exp 8*(1+y/8)^8 *
      ∏ p ∈ (Finset.range 98).filter Nat.Prime, (1+8*(p:ℝ)^(-s)) * (1-(p:ℝ)^(-s))^8) := by
  classical
  let s := 1+8/y
  let N := max 98 (⌊X⌋₊+1)
  let P := (range N).filter Nat.Prime
  let W (U : Finset ℕ) := (8:ℝ)^U.card
  have hP (m : ℕ) (hm : m ∈ T) : m.primeFactors ⊆ P := by
    intro p hp
    have hm' : m ≤ ⌊X⌋₊ := Nat.le_floor (hT m hm).2.2
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le
      (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hm')) (le_max_right ..)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hexp (m : ℕ) (hm : m ∈ T) : (9:ℝ)^m.primeFactors.card =
      ∑ U ∈ P.powerset, if U ⊆ m.primeFactors then W U else 0 := by
    have hf : P.powerset.filter (fun U => U ⊆ m.primeFactors) = m.primeFactors.powerset := by
      ext U
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans (hP m hm), h⟩⟩
    rw [← sum_filter, hf]
    simpa [W, show (1:ℝ)+8 = 9 by norm_num] using
      (prod_one_add (f := fun _ : ℕ => (8:ℝ)) m.primeFactors)
  have hc (U : Finset ℕ) (hU : U ∈ P.powerset) :
      (∑ m ∈ T, if U ⊆ m.primeFactors then W U else 0) ≤
        X * Real.exp 8 * ∏ p ∈ U, (8*(p:ℝ)^(-s)) := by
    have hcard := subset_count_bound T X y hX hy hxy (fun m hm => ⟨(hT m hm).1, (hT m hm).2.2⟩)
      U (fun p hp => (mem_filter.mp (mem_powerset.mp hU hp)).2)
    rw [← sum_filter, sum_const, nsmul_eq_mul, prod_mul_distrib, prod_const]
    calc
      _ ≤ (X * Real.exp 8 * ∏ p ∈ U, (p:ℝ)^(-s)) * W U :=
        mul_le_mul_of_nonneg_right hcard (by dsimp [W]; positivity)
      _ = _ := by dsimp [W]; ring
  have hs : 1 < s := by dsimp [s]; linarith [show 0 < 8/y by positivity]
  have hz := linear_euler_bound N (le_max_left ..) s hs
  have hinv : 1/(s-1) = y/8 := by dsimp [s]; field_simp; ring
  rw [hinv] at hz
  calc
    _ = ∑ m ∈ T, ∑ U ∈ P.powerset, if U ⊆ m.primeFactors then W U else 0 :=
      sum_congr rfl hexp
    _ = _ := sum_comm
    _ ≤ ∑ U ∈ P.powerset, X * Real.exp 8 * ∏ p ∈ U, (8*(p:ℝ)^(-s)) := sum_le_sum hc
    _ = X * Real.exp 8 * ∏ p ∈ P, (1+8*(p:ℝ)^(-s)) := by rw [prod_one_add, mul_sum]
    _ ≤ X * Real.exp 8 * _ := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by ring

end LegendreP2.Proofs.G14
