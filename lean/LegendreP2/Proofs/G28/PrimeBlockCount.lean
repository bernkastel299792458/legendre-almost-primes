import LegendreP2.Proofs.G28.Spectrum

/-! S7 FOURIER_PROOF. Bound the actual half-open exterior prime block by
strict reciprocal prefixes at the two endpoints in the 23 tier. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton LegendreInputs Finset
noncomputable section

private theorem prime_mem {x : ℝ} {q : ℕ} : q ∈ primesLT x ↔ (q:ℝ) < x ∧ q.Prime := by
  simp only [primesLT, Nat.mem_primesBelow, Nat.lt_ceil]

private theorem reciprocal_count (u v : ℝ) (huv : u ≤ v) :
    (((primesLT v).filter (fun q : ℕ => u ≤ (q:ℝ))).card : ℝ) ≤ v*(Hleft v-Hleft u) := by
  let Q := (primesLT v).filter (fun q : ℕ => u ≤ (q:ℝ))
  have sub : primesLT u ⊆ primesLT v := fun q h =>
    prime_mem.mpr ⟨(prime_mem.mp h).1.trans_le huv, (prime_mem.mp h).2⟩
  have eq : Q = primesLT v \ primesLT u := by
    ext q
    simp only [Q, mem_filter, mem_sdiff, prime_mem]
    constructor
    · rintro ⟨h, le⟩; exact ⟨h, fun low => le.not_gt low.1⟩
    · rintro ⟨h, lo⟩; exact ⟨h, le_of_not_gt fun lt => lo ⟨lt,h.2⟩⟩
  have diff : ∑ q ∈ Q, (q:ℝ)⁻¹ = Hleft v-Hleft u := by rw [eq, sum_sdiff_eq_sub sub]; rfl
  rw [← diff, mul_sum]
  change (Q.card : ℝ) ≤ _
  calc
    _ = ∑ _q ∈ Q, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro q hq
      have h := prime_mem.mp (mem_filter.mp hq).1
      rw [← div_eq_mul_inv]
      exact (one_le_div (by exact_mod_cast h.2.pos)).mpr h.1.le

/-- Strict prime prefixes on the actual half-open block. -/
theorem expBlock_log_count (h : PrimeEstimates) (e ell a b : ℝ)
    (he : 0 < e) (hL : e ≤ ell) (ha : 0 < a) (hab : a ≤ b) (tier : 23 ≤ e*a) :
    (((primesLT (Real.exp (ell*b))).filter (fun q : ℕ => Real.exp (ell*a) ≤ (q:ℝ))).card : ℝ) ≤
      Real.exp (ell*b)*(Real.log (b/a) + (42/100)/(e*a)^3) := by
  have hl := he.trans_le hL
  have hb := ha.trans_le hab
  have low := mul_le_mul_of_nonneg_right hL ha.le
  have high := mul_le_mul_of_nonneg_left hab hl.le
  have left := h.h23 _ (Real.exp_le_exp.mpr (tier.trans low))
  have right := h.h23 _ (Real.exp_le_exp.mpr (tier.trans (low.trans high)))
  simp only [center, Real.log_exp] at left right
  have err (x : ℝ) (hx : e*a ≤ x) : (21/100:ℝ)/x^3 ≤ (21/100)/(e*a)^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hx 3)
  have logratio : Real.log (ell*b)-Real.log (ell*a) = Real.log (b/a) := by
    rw [Real.log_mul hl.ne' hb.ne', Real.log_mul hl.ne' ha.ne',Real.log_div hb.ne' ha.ne']
    ring
  apply (reciprocal_count _ _ (Real.exp_le_exp.mpr high)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [show (42:ℝ)/100/(e*a)^3 = (21/100)/(e*a)^3+(21/100)/(e*a)^3 by ring]
  linarith only [(abs_le.mp left).1, (abs_le.mp right).2, err _ low, err _ (low.trans high), logratio]

/-- Rational relaxation used for the small Rosser moduli. -/
theorem expBlock_count (h : PrimeEstimates) (e ell a b : ℝ)
    (he : 0 < e) (hL : e ≤ ell) (ha : 0 < a) (hab : a ≤ b) (tier : 23 ≤ e*a) :
    (((primesLT (Real.exp (ell*b))).filter (fun q : ℕ => Real.exp (ell*a) ≤ (q:ℝ))).card : ℝ) ≤
      Real.exp (ell*b)*(b/a-1 + (42/100)/(e*a)^3) :=
  (expBlock_log_count h e ell a b he hL ha hab tier).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)) le_rfl) (Real.exp_pos _).le)

/-- V6 qnorm. The reciprocal-prefix and prime-count bounds both control
the same set, with frozen denominators evaluated at the left of the row. -/
theorem expBlock_qnorm (h : PrimeEstimates) (e ell a b : ℝ)
    (he : 0 < e) (hL : e ≤ ell) (ha : 0 < a) (hab : a ≤ b) (tier : 23 ≤ e*a) :
    (((primesLT (Real.exp (ell*b))).filter (fun q : ℕ => Real.exp (ell*a) ≤ (q:ℝ))).card : ℝ) ≤
      Real.exp (ell*b)*min (Real.log (b/a) + (42/100)/(e*a)^3) (63/50/(e*b)) := by
  let v := Real.exp (ell*b)
  let Q := (primesLT v).filter (fun q : ℕ => Real.exp (ell*a) ≤ (q:ℝ))
  have hb := ha.trans_le hab
  have hv : 1 < v := Real.one_lt_exp_iff.mpr (mul_pos (he.trans_le hL) hb)
  have sub : Q ⊆ Nat.primesLE ⌊v⌋₊ := by
    intro q hq
    obtain ⟨hlt,prime⟩ := prime_mem.mp (mem_filter.mp hq).1
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hlt.le,prime⟩
  have hc : (Q.card : ℝ) ≤ Nat.primeCounting ⌊v⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]; exact_mod_cast card_le_card sub
  have bound := hc.trans (h.count v hv).le
  rw [show Real.log v = ell*b by exact Real.log_exp _] at bound
  change (Q.card : ℝ) ≤ v*min _ _
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  apply le_min (expBlock_log_count h e ell a b he hL ha hab tier)
  apply bound.trans
  rw [show 63/50*v/(ell*b) = v*(63/50/(ell*b)) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
    (mul_pos he hb) (mul_le_mul_of_nonneg_right hL hb.le)) (Real.exp_pos _).le

end
end LegendreP2.Proofs.G28
