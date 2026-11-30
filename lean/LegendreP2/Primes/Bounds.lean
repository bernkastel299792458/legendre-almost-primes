import LegendreP2.Primes.Endpoints
import LegendreP2.Primes.Product

/-! F8 / P2, P4. Absolute products and the two moving endpoints.
Finite hypotheses concern only the interval below the Dusart threshold. -/
namespace LegendreP2.Primes

private theorem log14_of_large {x : ℝ} (hx : 2278383 ≤ x) : 14 ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le (by linarith)).mpr
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 14
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith

private theorem log22_of_large {x : ℝ} (hx : 4000000000 ≤ x) : 22 ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le (by linarith)).mpr
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 22
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith

private theorem exp_le_recip {z : ℝ} (hz : z < 1) :
    Real.exp z ≤ 1 / (1 - z) := by
  apply (le_div_iff₀ (by linarith)).mpr
  have e := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg z) (Real.exp_pos z).le
  simpa [← Real.exp_add] using e

theorem absolute_large (h : Dusart56) {x : ℝ} (hx : 2278383 ≤ x) :
    1 - 1/(2*(Real.log x)^2) ≤ productNorm x ∧
    productNorm x ≤ 1 + 1/(2*(Real.log x)^2) := by
  let u := Real.log x
  have hu : 14 ≤ u := log14_of_large hx
  have hu0 : 0 < u := by linarith
  have hx1 : 1 < x := by linarith
  have env := productNorm_enclosure hx1 (strict_of_dusart h hx)
  change Real.exp (-((1/5)/u^3)) ≤ productNorm x ∧
    productNorm x ≤ Real.exp ((1/5)/u^3 + 1/(2*(x-1))) at env
  have hterm : (1/5 : ℝ)/u^3 ≤ 1/(50*u^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ u-10 by linarith) (sq_nonneg u)]
  have series := Real.sum_le_exp_of_nonneg hu0.le 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have heu : Real.exp u = x := Real.exp_log (by linarith)
  rw [heu] at series
  have hpow : 9*u^2 ≤ 4*(x-1) := by
    nlinarith [mul_nonneg (show 0 ≤ u-14 by linarith) (sq_nonneg u)]
  have htail : 1/(2*(x-1)) ≤ 2/(9*u^2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hsum : (1/5 : ℝ)/u^3 + 1/(2*(x-1)) ≤ 1/(4*u^2) := by
    calc
      _ ≤ 1/(50*u^2) + 2/(9*u^2) := add_le_add hterm htail
      _ ≤ _ := by
        field_simp
        nlinarith [sq_nonneg u]
  have hw : 0 < 1/(4*u^2) := by positivity
  have hw' : 1/(4*u^2) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 14) hu]
  constructor
  · apply le_trans _ ((Real.one_sub_le_exp_neg _).trans env.1)
    change 1 - 1/(2*u^2) ≤ _
    have ht : (1/5 : ℝ)/u^3 ≤ 1/(2*u^2) :=
      hterm.trans (by apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith [sq_nonneg u])
    linarith
  · apply env.2.trans ((Real.exp_le_exp.mpr hsum).trans ?_)
    apply (exp_le_recip (by linarith : 1/(4*u^2) < 1)).trans
    change 1 / (1 - 1/(4*u^2)) ≤ 1 + 1/(2*u^2)
    have he : 1/(2*u^2) = 2*(1/(4*u^2)) := by ring
    rw [he, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hw.le (show 0 ≤ 1-2*(1/(4*u^2)) by linarith)]

theorem product_upper (h : Dusart56) (hf : finiteProductUpper) : productUpper := by
  intro x hx
  rcases lt_or_ge x 2278383 with hsmall | hlarge
  · exact hf x hx hsmall
  · exact (absolute_large h hlarge).2

theorem product_lower (h : Dusart56) (hf : finiteProductLower) : productLower := by
  intro x hx
  rcases lt_or_ge x 2278383 with hsmall | hlarge
  · exact hf x hx hsmall
  · exact (absolute_large h hlarge).1

private theorem dim_upper (h : Dusart56) {u : ℝ} (hf : u < 2278383 → productNorm u ≤ 1) :
    productNorm u ≤ 1 / (1 - ((1/5 : ℝ)/14^3 + 1/4000000)) := by
  rcases lt_or_ge u 2278383 with hs | hb
  · exact (hf hs).trans (by norm_num)
  have hl := log14_of_large hb
  have env := (productNorm_enclosure (by linarith : 1 < u) (strict_of_dusart h hb)).2
  apply env.trans ((Real.exp_le_exp.mpr _).trans (exp_le_recip (by norm_num)))
  apply add_le_add
  · apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    gcongr
  · apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith

private theorem dim_lower (h : Dusart56) {v b : ℝ} (hv : 2278383 ≤ v)
    (hb : 0 < b) (hv' : b ≤ Real.log v) : 1 - (1/5)/b^3 ≤ productNorm v := by
  have he := (productNorm_enclosure (by linarith : 1 < v) (strict_of_dusart h hv)).1
  apply le_trans _ ((Real.one_sub_le_exp_neg _).trans he)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr

theorem dimension_large (h : Dusart56) (hf : finiteMaximum) {u v : ℝ}
    (hu : 3 ≤ u) (hv : 2278383 ≤ v) :
    productNorm u < (1.00016 : ℝ) * productNorm v := by
  have hU := dim_upper h (hf u hu)
  have hV := dim_lower h hv (by norm_num) (log14_of_large hv)
  norm_num at hU hV
  linarith

theorem dimension_two_large (h : Dusart56) {u v : ℝ} (hu : 2278383 ≤ u) (hv : 2278383 ≤ v) :
    productNorm u < (1.00016 : ℝ) * productNorm v := by
  have hU := dim_upper h (u := u) (fun hh => (hu.not_gt hh).elim)
  have hV := dim_lower h hv (by norm_num) (log14_of_large hv)
  norm_num at hU hV
  linarith

theorem dimension4b (h : Dusart56) (hf : finiteMaximum) :
    dimension 4000000000 1.0001 := by
  intro u v hu _ hv
  have hU := dim_upper h (hf u hu)
  have hV := dim_lower h (by linarith : 2278383 ≤ v) (by norm_num) (log22_of_large hv)
  norm_num at hU hV
  linarith

private theorem dim_glue (h : Dusart56) (hm : finiteMaximum) {t K : ℝ}
    (hK : 1.00016 ≤ K) (hf : finiteDimension t K) : dimension t K := by
  intro u v hu huv ht
  rcases lt_or_ge v 2278383 with hs | hb
  · exact hf u v hu huv ht hs
  · exact (dimension_large h hm hu hb).trans_le
      (mul_le_mul_of_nonneg_right hK (productNorm_pos (by linarith)).le)

theorem dimension100000 (h : Dusart56) (hm : finiteMaximum)
    (hf : finiteDimension 100000 1.00028) : dimension 100000 1.00028 :=
  dim_glue h hm (by norm_num) hf

theorem dimension350000 (h : Dusart56) (hm : finiteMaximum)
    (hf : finiteDimension 350000 1.00027) : dimension 350000 1.00027 :=
  dim_glue h hm (by norm_num) hf

theorem dimension463181 (h : Dusart56) (hm : finiteMaximum)
    (hf : finiteDimension 463181 1.00027) : dimension 463181 1.00027 :=
  dim_glue h hm (by norm_num) hf

end LegendreP2.Primes
