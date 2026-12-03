import LegendreP2.Proofs.G03.All

/-! Vanlalngaia, *Explicit Mertens Sums*, Integers 17 (2017), A11, p. 15.
The third and fourth displays of Corollary 20 suffice for all nine prime
estimates. The third display covers the interval excluded by the fourth. -/
namespace LegendreP2.Vanlalngaia

open Set Filter
open scoped Topology

/-- Vanlalngaia, Explicit Mertens Sums (2017), Corollary 20, last two estimates.
The prime sum in the published statements includes primes equal to x. -/
structure Corollary20 : Prop where
  third : ∀ x : ℝ, 50000 ≤ x → LegendreP2.reciprocalBound (82 / 100) x
  fourth : ∀ x : ℝ, 2000000 ≤ x → x ∉ Icc ((10 : ℝ)^8) (Real.exp 22) →
    LegendreP2.reciprocalBound (21 / 100) x

/-- Pass to the left limit where the published inclusive estimate applies. -/
private theorem leftLimit {c x : ℝ} (hx : 1 < x)
    (h : ∀ᶠ y in 𝓝[<] x, LegendreP2.reciprocalBound c y) :
    |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant|
      ≤ c / (Real.log x)^3 := by
  have hlog := Real.log_pos hx
  have hc : ContinuousAt (fun y : ℝ => |LegendreP2.Hleft x - Real.log (Real.log y) - LegendreP2.mertensConstant|) x := by
    fun_prop (disch := positivity)
  have hd : ContinuousAt (fun y : ℝ => c / (Real.log y)^3) x := by
    fun_prop (disch := positivity)
  apply le_of_tendsto_of_tendsto (b := 𝓝[<] x) (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hd.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [h, LegendreP2.Primes.eventually_primeH_left (zero_lt_one.trans hx)] with y hy he
  rw [← he]
  exact hy

private theorem coarse (h : Corollary20) (x : ℝ) (hx : 2278383 ≤ x) :
    |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant|
      ≤ (82/100 : ℝ)/(Real.log x)^3 := by
  apply leftLimit (by linarith)
  filter_upwards [Ioo_mem_nhdsLT (show (50000 : ℝ) < x by linarith)] with y hy
  exact h.third y hy.1.le

private theorem fineBelow (h : Corollary20) (x : ℝ) (hx : 2278383 ≤ x) (hb : x ≤ (10:ℝ)^8) :
    |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant|
      ≤ (21/100 : ℝ)/(Real.log x)^3 := by
  apply leftLimit (by linarith)
  filter_upwards [Ioo_mem_nhdsLT (show (2000000 : ℝ) < x by linarith)] with y hy
  exact h.fourth y hy.1.le (fun hbad => (hy.2.trans_le hb).not_ge hbad.1)

private theorem tier23 (h : Corollary20) : LegendreInputs.endpointBudget 23 (21/100) := by
  apply (LegendreP2.Proofs.G03.endpointBudget_iff _ _).mpr
  intro x hx
  have h22 : Real.exp 22 < x := (Real.exp_lt_exp.mpr (by norm_num : (22:ℝ) < 23)).trans_le hx
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 22
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  have low : (2000000:ℝ) ≤ Real.exp 22 := by linarith
  apply leftLimit (by linarith)
  filter_upwards [Ioo_mem_nhdsLT h22] with y hy
  exact h.fourth y (low.trans hy.1.le) (fun hbad => hy.1.not_ge hbad.2)

private theorem lowTier (h : Corollary20) {s c : ℝ}
    (hsc : s = 7 ∧ c = 5/2 ∨ s = 11 ∧ c = 1) :
    LegendreInputs.endpointBudget s c := by
  intro x hx
  by_cases ht : x ≤ 2278383
  · exact LegendreP2.Proofs.G03.finitePrimeChecks.recip x s c hsc hx ht
  · have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hc : (82/100:ℝ) ≤ c := by rcases hsc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
    rw [LegendreP2.Proofs.G03.error_eq]
    exact (coarse h x (by linarith)).trans (div_le_div_of_nonneg_right hc (by positivity))

private theorem expLower (x : ℝ) (hx : 1 < x) :
    Real.exp (-|LegendreInputs.Hleft x - LegendreInputs.center x|) ≤ LegendreInputs.productNorm x := by
  have hp := LegendreP2.Primes.productNorm_pos hx
  rw [← LegendreP2.Proofs.G03.productNorm_eq] at hp
  apply (Real.le_log_iff_exp_le hp).mp
  linarith only [(LegendreP2.Proofs.G03.productCorrection x hx).1,
    le_abs_self (LegendreInputs.Hleft x - LegendreInputs.center x)]

private theorem cutoffLog {x : ℝ} (hx : 2278383 ≤ x) : 14 ≤ Real.log x := by
  have lower := Real.log_le_log (by positivity : 0 < (2 : ℝ)^21)
    (show (2 : ℝ)^21 ≤ x by exact (by norm_num : (2 : ℝ)^21 ≤ 2278383).trans hx)
  rw [Real.log_pow] at lower
  norm_num1 at *
  linarith [Real.log_two_gt_d9]

private theorem largeLog {x : ℝ} (hx : (10 : ℝ)^8 ≤ x) : 459/25 ≤ Real.log x := by
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^53)
    (by norm_num : (2 : ℝ)^53 ≤ ((10:ℝ)^8)^2)
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at h
  have mono := Real.log_le_log (by positivity : 0 < (10:ℝ)^8) hx
  rw [Real.log_pow] at mono
  norm_num1 at *
  linarith [Real.log_two_gt_d9]

private theorem uniformError
    (a : ∀ x : ℝ, 2278383 ≤ x →
      |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant| ≤
        (82/100 : ℝ)/(Real.log x)^3)
    (b : ∀ x : ℝ, 2278383 ≤ x → x ≤ (10:ℝ)^8 →
      |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant| ≤
        (21/100 : ℝ)/(Real.log x)^3) :
    ∀ x : ℝ, 2278383 ≤ x →
      |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant| ≤
        (133/1000000 : ℝ) := by
  intro x hx
  by_cases small : x ≤ (10:ℝ)^8
  · apply (b x hx small).trans
    have h := cutoffLog hx
    calc (21/100:ℝ)/(Real.log x)^3 ≤ (21/100:ℝ)/14^3 := by gcongr
         _ ≤ _ := by norm_num
  · apply (a x hx).trans
    have h := largeLog (le_of_not_ge small)
    calc (82/100:ℝ)/(Real.log x)^3 ≤ (82/100:ℝ)/(459/25)^3 := by gcongr
         _ ≤ _ := by norm_num

open LegendreP2 LegendreP2.Primes LegendreP2.Proofs.G03

private theorem absolute_large (h : ∀ x : ℝ, 2278383 ≤ x →
    |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant| ≤
      (82/100 : ℝ)/(Real.log x)^3) {x : ℝ} (hx : 2278383 ≤ x) :
    1 - 1/(2*(Real.log x)^2) ≤ productNorm x ∧
    productNorm x ≤ 1 + 1/(2*(Real.log x)^2) := by
  let u := Real.log x
  have hu : 14 ≤ u := cutoffLog hx
  have hu0 : 0 < u := by linarith
  have hx1 : 1 < x := by linarith
  have env := productNorm_enclosure hx1 (h x hx)
  change Real.exp (-((82/100)/u^3)) ≤ productNorm x ∧
    productNorm x ≤ Real.exp ((82/100)/u^3 + 1/(2*(x-1))) at env
  have hterm : (82/100 : ℝ)/u^3 ≤ 1/(16*u^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ u-14 by linarith) (sq_nonneg u)]
  have series := Real.sum_le_exp_of_nonneg hu0.le 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have heu : Real.exp u = x := Real.exp_log (by linarith)
  rw [heu] at series
  have hpow : 8*u^2 ≤ 3*(x-1) := by
    nlinarith [mul_nonneg (show 0 ≤ u-14 by linarith) (sq_nonneg u)]
  have htail : 1/(2*(x-1)) ≤ 3/(16*u^2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hsum : (82/100 : ℝ)/u^3 + 1/(2*(x-1)) ≤ 1/(4*u^2) := by
    calc
      _ ≤ 1/(16*u^2) + 3/(16*u^2) := add_le_add hterm htail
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
    have ht : (82/100 : ℝ)/u^3 ≤ 1/(2*u^2) :=
      hterm.trans (by apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith [sq_nonneg u])
    linarith
  · apply env.2.trans ((Real.exp_le_exp.mpr hsum).trans ?_)
    apply (Real.exp_bound_div_one_sub_of_interval hw.le (by linarith : 1/(4*u^2) < 1)).trans
    change 1 / (1 - 1/(4*u^2)) ≤ 1 + 1/(2*u^2)
    have he : 1/(2*u^2) = 2*(1/(4*u^2)) := by ring
    rw [he, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hw.le (show 0 ≤ 1-2*(1/(4*u^2)) by linarith)]

private theorem productBounds (h : ∀ x : ℝ, 2278383 ≤ x →
    |LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant| ≤
      (82/100 : ℝ)/(Real.log x)^3) :
  LegendreInputs.productUpper ∧ LegendreInputs.productLower := by
  constructor
  · intro x hx
    by_cases hs : x ≤ 2278383
    · exact finitePrimeChecks.upper x hx hs
    · rw [productNorm_eq]
      exact (absolute_large h (le_of_not_ge hs)).2
  · intro x hx
    by_cases hs : x ≤ 2278383
    · exact finitePrimeChecks.lower x hx hs
    · rw [productNorm_eq]
      exact (absolute_large h (le_of_not_ge hs)).1


private theorem dimensionBound
    (h : ∀ x : ℝ, 2278383 ≤ x →
      |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ (133/1000000 : ℝ)) :
    LegendreInputs.dimension 463181 (100027/100000) := by
  have bounds {x : ℝ} (hx : 2278383 ≤ x) :
      999867/1000000 ≤ LegendreInputs.productNorm x ∧
      LegendreInputs.productNorm x ≤ 1000135/1000000 := by
    rw [Proofs.G03.productNorm_eq]
    obtain ⟨lo, hi⟩ := Primes.productNorm_enclosure (by linarith : 1 < x) (h x hx)
    have tail : 1/(2*(x-1)) ≤ (1/1000000 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    constructor
    · exact (by norm_num : (999867/1000000 : ℝ) ≤ 1 - 133/1000000).trans
        ((Real.one_sub_le_exp_neg _).trans lo)
    · calc
        productNorm x ≤ Real.exp (133/1000000 + 1/(2*(x-1))) := hi
        _ ≤ Real.exp (134/1000000 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1/(1-(134/1000000 : ℝ)) :=
          Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
        _ ≤ 1000135/1000000 := by norm_num
  intro u v hu huv hv
  rcases le_total v 2278383 with hvT | hvT
  · exact Proofs.G03.finiteProductRatio u v hu huv hv hvT
  have lower := (bounds hvT).1
  have upper : LegendreInputs.productNorm u ≤ 1000135/1000000 := by
    rcases le_total u 2278383 with huT | huT
    · exact (Proofs.G03.finiteProductMax u hu huT).trans (by norm_num)
    · exact (bounds huT).2
  linarith only [upper, lower]

/-- The nine sieve estimates follow from two published bounds in Corollary 20. -/
theorem primeEstimates (h : Corollary20) : LegendreInputs.PrimeEstimates := by
  obtain ⟨upper, lower⟩ := productBounds (coarse h)
  exact ⟨lowTier h (Or.inl ⟨rfl, rfl⟩), lowTier h (Or.inr ⟨rfl, rfl⟩), tier23 h,
    upper, lower, expLower, dimensionBound (uniformError (coarse h) (fineBelow h)),
    Proofs.G03.countUpper_iff.mpr Primes.primeCountUpper, Proofs.G03.halfBoxEstimate (tier23 h)⟩

end LegendreP2.Vanlalngaia
