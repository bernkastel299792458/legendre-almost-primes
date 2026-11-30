import LegendreP2.Primes.ProductFinite
import LegendreP2.Primes.ProductGamma
import LegendreP2.Primes.ProductSmallCheck

/-! F8 / P2. Each interval (a,b] uses V(a+1) and V(b) as its upper and
lower products. This reduces 1099 elementary cells to 53 checked bands. -/
namespace LegendreP2.Primes


private theorem rationalV_eq (n : ℕ) : (rationalV n : ℝ) = V (n : ℝ) := by
  induction n with
  | zero =>
    have h : primesLT 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (Nat.cast_nonneg (α := ℝ) p).not_gt (Finset.mem_filter.mp hp).2
    simp [rationalV, V, h]
  | succ n ih =>
    rw [V_nat_add n 1, rationalV, Rat.cast_mul, ih]
    simp only [Finset.prod_range_one, add_zero]
    split_ifs <;> push_cast <;> rfl

private theorem productLogN_correct {n : ℕ} (hn : 0 < n) :
    ((productLogN n).1 : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ ((productLogN n).2 : ℝ) := by
  have hnat := (Nat.le_log2 (Nat.ne_of_gt hn)).mp (le_refl n.log2)
  have hrat : 1 ≤ (n:ℚ)/(2:ℚ)^n.log2 := by
    apply (one_le_div (by positivity)).mpr
    exact_mod_cast hnat
  have h := scaledLogBounds_correct n.log2 6 _ hrat
  push_cast at h
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))] at h
  exact h

private theorem V_nat_antitone : Antitone (fun n : ℕ => V (n : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [V_nat_add n 1]
  simp only [Finset.prod_range_one, add_zero]
  split_ifs
  · exact mul_le_of_le_one_right (V_pos _).le (sub_le_self _ (by positivity))
  · simp

private theorem find_productBand {a : ℕ} {bs : List ℕ} (h : productBands a bs = true)
    {x : ℝ} (ha : (a : ℝ) < x) (hx : x ≤ 1100) :
    ∃ i j : ℕ, (i : ℝ) < x ∧ x ≤ (j : ℝ) ∧ productBand i j = true := by
  induction bs generalizing a with
  | nil =>
    simp only [productBands, decide_eq_true_eq] at h
    have h' : (1100 : ℝ) ≤ a := by exact_mod_cast h
    linarith
  | cons b bs ih =>
    rw [productBands, Bool.and_eq_true] at h
    rcases le_or_gt x (b:ℝ) with H | H
    · exact ⟨a,b,ha,H,h.1⟩
    · exact ih h.2 H

private theorem small_bounds {x : ℝ} (hx : 1 < x) (hT : x ≤ 1100) :
    productNorm x ≤ 1+1/(2*(Real.log x)^2) ∧
    (285 ≤ x → 1-1/(2*(Real.log x)^2) ≤ productNorm x) := by
  obtain ⟨a,b,ha,hb,hr⟩ := find_productBand productBands_checked (by exact_mod_cast hx) hT
  simp only [productBand, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hr
  have hx0 : 0 < x := by linarith
  have bp : (0:ℝ) < b := hx0.trans_le hb
  have logHi := (productLogN_correct (by exact_mod_cast bp)).2
  have logxHi := (Real.log_le_log hx0 hb).trans logHi
  have logPos := Real.log_pos hx
  have hfee : 1/(2*((productLogN b).2:ℝ)^2) ≤ 1/(2*(Real.log x)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hVa : V x ≤ V ((a+1 : ℕ):ℝ) := by
    rw [← V_ceil x]
    exact V_nat_antitone (Nat.lt_ceil.mpr ha)
  have hVb : V (b:ℝ) ≤ V x := by
    rw [← V_ceil x]
    exact V_nat_antitone (Nat.ceil_le.mpr hb)
  constructor
  · have h := Rat.cast_le (K := ℝ) |>.mpr hr.1
    push_cast at h
    rw [rationalV_eq] at h
    apply le_trans _ (h.trans (add_le_add (le_refl 1) hfee))
    unfold productNorm
    exact mul_le_mul (mul_le_mul exp_euler_bounds.2 logxHi logPos.le (by norm_num)) hVa
      (V_pos _).le (mul_nonneg (by norm_num) (logPos.le.trans logxHi))
  · intro h285
    have h285b : (285:ℝ) ≤ b := h285.trans hb
    have h285n : 285 ≤ b := by exact_mod_cast h285b
    have hrat := hr.2.resolve_left (by omega)
    have h := Rat.cast_le (K := ℝ) |>.mpr hrat
    push_cast at h
    rw [rationalV_eq] at h
    have hl := (productLogN_correct (n := max 285 a) (by omega)).1
    have hm : (((max 285 a : ℕ):ℝ)) ≤ x := by push_cast; exact max_le h285 ha.le
    have hm0 : (0:ℝ) < (max 285 a : ℕ) := by exact_mod_cast (show 0 < max 285 a by omega)
    have hlx := hl.trans (Real.log_le_log hm0 hm)
    apply (sub_le_sub_left hfee 1).trans (h.trans _)
    unfold productNorm
    apply mul_le_mul _ hVb (V_pos _).le (mul_nonneg (Real.exp_pos _).le logPos.le)
    exact (mul_le_mul_of_nonneg_left hlx (by norm_num : (0:ℝ) ≤ 178104/100000)).trans
      (mul_le_mul_of_nonneg_right exp_euler_bounds.1 logPos.le)

theorem productUpper_small {x : ℝ} (hx : 1 < x) (hT : x ≤ 1100) :
    productNorm x ≤ 1 + 1/(2*(Real.log x)^2) := (small_bounds hx hT).1

theorem productLower_small {x : ℝ} (hx : 285 ≤ x) (hT : x ≤ 1100) :
    1 - 1/(2*(Real.log x)^2) ≤ productNorm x := (small_bounds (by linarith) hT).2 hx

end LegendreP2.Primes
