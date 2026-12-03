import Block16Paid
import BudgetNumbers

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
noncomputable section

theorem radius_exp_bound (n : ℕ) (onRow : row.Contains (logX n)) : radius n ≤ exp 34 := by
  have U : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have t : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ); norm_num
  have r : 0<(rad:ℝ) := by exact_mod_cast (by decide +kernel : 0<rad)
  rw [radius,cutExp]
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left U t.le) r.le).trans
  exact_mod_cast (by decide +kernel : row.tau*228*rad ≤ 34)

theorem spacing_log_bound (n g e j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    capLog (V n g e j) ≤ 228 := by
  have gr : (1:ℝ)≤g := by exact_mod_cast hg
  have er : (1:ℝ)≤e := by exact_mod_cast he
  have vp : 0 < V n g e j := by unfold V oddBoxTop; have := radius_pos n; positivity
  have e34 : 1≤exp 34 := Real.one_le_exp (by norm_num)
  have vcap : V n g e j≤exp 34 := by
    unfold V oddBoxTop
    apply (div_le_self (by have := radius_pos n;positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans
    exact (div_le_self (radius_pos n).le (one_le_mul_of_one_le_of_one_le gr er)).trans (radius_exp_bound n onRow)
  have four : (4:ℝ)≤exp 2 := by apply le_of_lt;interval_cert 14 14
  have up : 2*V n g e j+2 ≤ exp (2+34) :=
    (show 2*V n g e j+2 ≤4*exp 34 by linarith).trans
      (by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right four (Real.exp_pos _).le)
  have logged := Real.log_le_log (show 0<2*V n g e j+2 by linarith) up
  rw [Real.log_exp] at logged
  unfold capLog; linarith

theorem large_input (n : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n)) : (10000:ℝ) ≤ n := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have en : exp (logX n/2) = n := by
    unfold logX; rw [Real.log_pow];norm_num;exact Real.exp_log hnp
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have h : (10000:ℝ) ≤ exp 10 := by apply le_of_lt; interval_cert 25 21
  exact h.trans ((Real.exp_le_exp.mpr (show (10:ℝ)≤logX n/2 by linarith)).trans en.le)

theorem stationary_constant (n : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n)) :
    Real.sqrt (20/Real.sqrt 2)*(1+2/(n:ℝ))^(1/4:ℝ) ≤ 3761/1000 := by
  have h := large_input n hn onRow
  have npos : 0<(n:ℝ) := by linarith
  have ratio := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<10000) h
  have cr : Real.sqrt (20/Real.sqrt 2)*(1+2/(10000:ℝ))^(1/4:ℝ) < 3761/1000 := by interval_cert 40 28
  apply le_trans _ cr.le
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.rpow_le_rpow (by positivity) (by linarith only [ratio]) (by norm_num)

theorem fixed_constants : Real.sqrt (51/100) ≤ 715/1000 ∧ Real.sqrt (5/2) ≤ 1582/1000 := by
  constructor <;> apply le_of_lt <;> interval_cert 36 24

theorem inverse_constant (n g e j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    Real.sqrt (2*capLog (V n g e j)/Real.pi) ≤ 1206/100 := by
  have cap : Real.sqrt (2*228/Real.pi)<1206/100 := by interval_cert 36 24
  apply le_trans _ cap.le
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (spacing_log_bound n g e j onRow hg he)
    (by norm_num)) Real.pi_pos.le

#print axioms fixed_constants
#print axioms inverse_constant
#print axioms stationary_constant
end
end ClosedCusp.Block16
