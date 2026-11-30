import LegendreP2.Primes.Product

/-! F8, L0b §3 (4)–(5). Cover the real finite bridge by the cells
`(n - 1,n]`. Within a cell the prime product stays constant. One prefix
maximum for each upper endpoint suffices for all earlier lower endpoints. -/
namespace LegendreP2.Primes

/-- Value in the cell ending at n, extrapolated to t from inside that cell. -/
noncomputable def cellProduct (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log t * V (n : ℝ)

theorem cellProduct_mono (n : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    cellProduct n s ≤ cellProduct n t := by
  apply mul_le_mul_of_nonneg_right _ (V_pos _).le
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hs hst) (Real.exp_pos _).le

theorem productNorm_eq_cell (x : ℝ) : productNorm x = cellProduct ⌈x⌉₊ x := by
  simp only [productNorm, cellProduct, V_ceil]

private theorem productNorm_le_ceil {x : ℝ} (hx : 0 < x) :
    productNorm x ≤ productNorm (⌈x⌉₊ : ℝ) := by
  rw [productNorm_eq_cell x]
  exact cellProduct_mono _ hx (Nat.le_ceil x)

theorem ceil_pred_lt {x : ℝ} (hx : 0 < x) : (⌈x⌉₊ : ℝ) - 1 < x := by
  have hn := Nat.ceil_pos.mpr hx
  have h := Nat.lt_ceil.mp (show ⌈x⌉₊ - 1 < ⌈x⌉₊ by omega)
  simpa only [Nat.cast_sub (show 1 ≤ ⌈x⌉₊ by omega), Nat.cast_one] using h

theorem logFee_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 / (2 * (Real.log y)^2) ≤ 1 / (2 * (Real.log x)^2) := by
  have h := Real.log_pos hx
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem finiteProductUpper_of_rows
    (rows : ∀ n : ℕ, 2 ≤ n → n ≤ 2278383 →
      productNorm (n : ℝ) ≤ 1 + 1 / (2 * (Real.log (n : ℝ))^2)) : finiteProductUpper := by
  intro x hx hT
  have hn : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
  have hT' : ⌈x⌉₊ ≤ 2278383 := Nat.ceil_le.mpr (by exact_mod_cast hT.le)
  exact (productNorm_le_ceil (by linarith)).trans
    ((rows _ hn hT').trans (add_le_add (le_refl 1) (logFee_anti hx (Nat.le_ceil x))))

theorem finiteProductLower_of_rows
    (rows : ∀ n : ℕ, 285 ≤ n → n ≤ 2278383 →
      1 - 1 / (2 * (Real.log (n : ℝ))^2) ≤ cellProduct n (max 285 ((n : ℝ) - 1))) :
    finiteProductLower := by
  intro x hx hT
  have hx0 : 0 < x := by linarith
  have hn : 285 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
  have hT' : ⌈x⌉₊ ≤ 2278383 := Nat.ceil_le.mpr (by exact_mod_cast hT.le)
  rw [productNorm_eq_cell x]
  apply (sub_le_sub_left (logFee_anti (by linarith : 1 < x) (Nat.le_ceil x)) 1).trans
  apply (rows _ hn hT').trans
  exact cellProduct_mono _ (lt_max_of_lt_left (by norm_num))
    (max_le hx (ceil_pred_lt hx0).le)

theorem finiteMaximum_of_rows
    (rows : ∀ n : ℕ, 3 ≤ n → n ≤ 2278383 → productNorm (n : ℝ) ≤ 1) : finiteMaximum := by
  intro x hx hT
  have hn : 3 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
  exact (productNorm_le_ceil (by linarith)).trans (rows _ hn (Nat.ceil_le.mpr (by exact_mod_cast hT.le)))

/-- The cap at n bounds right endpoints through n. Only a single prior cap
enters each row, so both varying endpoints require a linear scan. -/
theorem finiteDimension_of_rows {vMin K : ℝ} (hMin : 0 < vMin) (hK : 1 < K)
    (cap : ℕ → ℝ) (mono : Monotone cap)
    (upper : ∀ n : ℕ, 3 ≤ n → n ≤ 2278383 → productNorm (n : ℝ) ≤ cap n)
    (rows : ∀ n : ℕ, vMin ≤ (n : ℝ) → n ≤ 2278383 →
      cap (n - 1) < K * cellProduct n (max vMin ((n : ℝ) - 1))) : finiteDimension vMin K := by
  intro u v hu huv hMinv hvT
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le huv
  have huv' : ⌈u⌉₊ ≤ ⌈v⌉₊ := Nat.ceil_le.mpr (huv.trans (Nat.le_ceil v))
  have hu' : 3 ≤ ⌈u⌉₊ := by exact_mod_cast hu.trans (Nat.le_ceil u)
  have hvT' : ⌈v⌉₊ ≤ 2278383 := Nat.ceil_le.mpr (by exact_mod_cast hvT.le)
  by_cases he : ⌈u⌉₊ = ⌈v⌉₊
  · have h : productNorm u ≤ productNorm v := by
      rw [productNorm_eq_cell u, productNorm_eq_cell v, he]
      exact cellProduct_mono _ hu0 huv
    have hp := productNorm_pos (by linarith : 1 < v)
    exact h.trans_lt (lt_mul_of_one_lt_left hp hK)
  · have h := (productNorm_le_ceil hu0).trans ((upper _ hu' (huv'.trans hvT')).trans
        (mono (show ⌈u⌉₊ ≤ ⌈v⌉₊ - 1 by omega)))
    apply h.trans_lt
    apply (rows _ (hMinv.trans (Nat.le_ceil v)) hvT').trans_le
    rw [productNorm_eq_cell v]
    exact mul_le_mul_of_nonneg_left
      (cellProduct_mono _ (lt_max_of_lt_left hMin) (max_le hMinv (ceil_pred_lt hv0).le))
      (by linarith)

end LegendreP2.Primes
