import LegendreP2.Primes.ProductCore

/-! F8, L0b §3 (4)–(5). The normalized strict prime product is the
exponential of the strict reciprocal-sum error with its exact correction tail. -/
namespace LegendreP2.Primes

open Finset

private theorem primesLT_eq_filter_range (x : ℝ) :
    primesLT x = (range ⌈x⌉₊).filter Nat.Prime := by
  classical
  ext p
  simp only [primesLT, primesLE, mem_filter, mem_range, Nat.lt_succ_iff, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨_, hp⟩, hpx⟩
    exact ⟨hpx, hp⟩
  · rintro ⟨hpx, hp⟩
    exact ⟨⟨Nat.le_floor hpx.le, hp⟩, hpx⟩

private theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).2 hp')

theorem V_pos (x : ℝ) : 0 < V x := by
  unfold V
  rw [primesLT_eq_filter_range]
  exact prod_pos fun p hp => factor_pos (mem_filter.mp hp).2

theorem V_ceil (x : ℝ) : V (⌈x⌉₊ : ℝ) = V x := by
  simp only [V, primesLT_eq_filter_range, Nat.ceil_natCast]

/-- The multiplicative block checked by the integer rounding routine. -/
theorem V_nat_add (a n : ℕ) :
    V ((a + n : ℕ) : ℝ) = V (a : ℝ) *
      ∏ i ∈ range n, if (a+i).Prime then 1 - ((a+i : ℕ) : ℝ)⁻¹ else 1 := by
  simp only [V, primesLT_eq_filter_range, Nat.ceil_natCast, prod_filter, prod_range_add]

theorem productNorm_pos {x : ℝ} (hx : 1 < x) : 0 < productNorm x :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.log_pos hx)) (V_pos x)

private theorem correction_sum (x : ℝ) :
    ∑ i ∈ range ⌈x⌉₊, primeCorrection i = -(Real.log (V x) + Hleft x) := by
  classical
  have hlog : Real.log (V x) = ∑ p ∈ primesLT x, Real.log (1 - (p : ℝ)⁻¹) := by
    apply Real.log_prod
    intro p hp
    rw [primesLT_eq_filter_range] at hp
    exact (factor_pos (mem_filter.mp hp).2).ne'
  rw [hlog, Hleft, ← sum_add_distrib, ← sum_neg_distrib, primesLT_eq_filter_range,
    sum_filter]
  rfl

private theorem mertensConstant_eq :
    mertensConstant = Real.eulerMascheroniConstant - ∑' n : ℕ, primeCorrection n := by
  unfold mertensConstant
  have he : (∑' p : {p : ℕ // Nat.Prime p}, (Real.log (1 - (p.val : ℝ)⁻¹) + (p.val : ℝ)⁻¹))
      = ∑' p : {p : ℕ // Nat.Prime p}, -primeCorrection p.val := by
    apply tsum_congr
    intro p
    simp [primeCorrection, p.property]
  rw [he, tsum_neg]
  have hh := tsum_subtype {p : ℕ | Nat.Prime p} primeCorrection
  have hi : Set.indicator {p : ℕ | Nat.Prime p} primeCorrection = primeCorrection := by
    funext n
    by_cases hp : n.Prime <;> simp [Set.indicator, hp, primeCorrection]
  rw [hi] at hh
  exact congrArg (fun s : ℝ => Real.eulerMascheroniConstant + -s) hh

theorem log_productNorm {x : ℝ} (hx : 1 < x) :
    Real.log (productNorm x) =
      -(Hleft x - Real.log (Real.log x) - mertensConstant) + primeCorrectionTail x := by
  have hV := V_pos x
  have hs := primeCorrection_summable.sum_add_tsum_nat_add ⌈x⌉₊
  rw [correction_sum x] at hs
  simp only [productNorm, Real.log_mul (mul_pos (Real.exp_pos _) (Real.log_pos hx)).ne' hV.ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.log_pos hx).ne', Real.log_exp,
    mertensConstant_eq, primeCorrectionTail]
  linarith

theorem productNorm_enclosure {x δ : ℝ} (hx : 1 < x)
    (hE : |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ δ) :
    Real.exp (-δ) ≤ productNorm x ∧
    productNorm x ≤ Real.exp (δ + 1 / (2 * (x - 1))) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hE
  obtain ⟨hq₀, hq₁⟩ := primeCorrectionTail_bounds hx
  have he := log_productNorm hx
  constructor
  · apply (Real.le_log_iff_exp_le (productNorm_pos hx)).mp
    linarith
  · apply (Real.log_le_iff_le_exp (productNorm_pos hx)).mp
    linarith

end LegendreP2.Primes
