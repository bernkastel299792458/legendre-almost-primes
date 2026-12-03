import WideMarks
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
noncomputable section
set_option maxHeartbeats 1200000

/-- The constant additive term in the full Gram denominator offsets most of
the additive term in the numerator, uniformly also when log R grows without bound. -/
theorem discountWithGram {R alpha beta : ℝ} {p : ℕ} (prime : p.Prime)
    (hR : 1<R) (inside : (p:ℝ)<R) (large : 28 ≤ log p)
    (rel : log R ≤ 5*log p) (den : log R+1.3 ≤ gram (gramSupport R R))
    (ha : 0≤alpha) (hb : 0≤beta) (frac : 1.3 ≤ beta*log R)
    (check : alpha*(1+beta) ≤ 0.9934) :
    alpha*log p ≤ log R*(1+selbergCoeff (gramSupport R R) p) := by
  let w := selbergCoeff (gramSupport R R) p
  have hp : (0:ℝ)<p := by exact_mod_cast prime.pos
  have hr := log_pos hR
  have pbig : (100001:ℝ) ≤ p := by
    have e : (100001:ℝ) < exp 12 := by interval_cert 28 16
    exact (e.le.trans (exp_le_exp.mpr (by linarith only [large]))).trans_eq (exp_log hp)
  have factor : (p:ℝ)/((p:ℝ)-1) ≤ 1.00001 := by
    rw [div_le_iff₀ (by linarith only [pbig] : (0:ℝ)<p-1)]
    linarith only [pbig]
  have up := (G13.full_gram (R/p) ((one_le_div hp).mpr inside.le)).2.1
  rw [log_div (zero_lt_one.trans hR).ne' hp.ne'] at up
  have pos : 0 ≤ gram (gramSupport (R/p) (R/p)) := sum_nonneg fun _ _ => by positivity
  have nr : |w| * (log R+1.3) ≤ 1.00001*(log R-log p+1.48) :=
    (mul_le_mul_of_nonneg_left den (abs_nonneg w)).trans
      ((primeCoeff_gram R R p prime hR).trans (mul_le_mul factor up pos (by norm_num)))
  have neg := mul_le_mul_of_nonneg_right (neg_le_abs w) (by linarith only [hr] : 0≤log R+1.3)
  have ls : 0.9934*log p ≤ (log R+1.3)*(1+w) := by
    linarith only [large,rel,nr,neg]
  have wn : 0≤1+w := nonneg_of_mul_nonneg_right ((by linarith only [large] : 0≤0.9934*log p).trans ls)
    (by linarith only [hr] : 0<log R+1.3)
  have fin : (1+beta)*(alpha*log p) ≤ (1+beta)*(log R*(1+w)) := by
    calc _ = (alpha*(1+beta))*log p := by ring
         _ ≤ 0.9934*log p := mul_le_mul_of_nonneg_right check (by linarith only [large])
         _ ≤ (log R+1.3)*(1+w) := ls
         _ ≤ ((1+beta)*log R)*(1+w) := mul_le_mul_of_nonneg_right (by linarith only [frac]) wn
         _ = _ := by ring
  exact le_of_mul_le_mul_left fin (by linarith only [hb] : 0<1+beta)

theorem additiveGram {R : ℝ} (hR : 1<R) (large : 60 ≤ log R) :
    log R+1.3 ≤ gram (gramSupport R R) := by
  have h := (G13.full_gram R hR.le).2.2
  rw [rpow_def_of_pos (zero_lt_one.trans hR)] at h
  have expSmall : exp (-(20:ℝ)) < 1/10000 := by interval_cert 22 16
  have e := (exp_le_exp.mpr (by linarith only [large] : log R * -(1/3:ℝ) ≤ -20)).trans expSmall.le
  linarith only [h,e]

theorem sharpDiscount {R alpha : ℝ} {p : ℕ} (pp : p.Prime) (hR : 1<R) (inside : (p:ℝ)<R)
    (large : 28 ≤ log p) (rel : log R ≤ 5*log p)
    (regime : (alpha=0.97 ∧ 60≤log R) ∨ (alpha=0.98 ∧ 100≤log R)) :
    alpha*log p ≤ log R*(1+selbergCoeff (gramSupport R R) p) := by
  rcases regime with ⟨rfl,hh⟩ | ⟨rfl,hh⟩
  · exact discountWithGram (beta:=13/600) pp hR inside large rel (additiveGram hR hh)
      (by norm_num) (by norm_num) (by linarith only [hh]) (by norm_num)
  · exact discountWithGram (beta:=13/1000) pp hR inside large rel (additiveGram hR (by linarith only [hh]))
      (by norm_num) (by norm_num) (by linarith only [hh]) (by norm_num)

#print axioms sharpDiscount
end
end K1Next.Wide
