import ParityPrice
import LegendreP2.Proofs.G28.SquarePrice
import LegendreP2.Proofs.G13.FullGram

namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
noncomputable section
set_option maxHeartbeats 1800000

/-- Uniform singleton discount at every radius, including unbounded rays. -/
theorem fullDiscount {R : ℝ} {p : ℕ} (prime : p.Prime) (hR : 1 < R)
    (inside : (p:ℝ)<R) (large : 28 ≤ log p) (rel : log R ≤ 5*log p) :
    (94/100 : ℝ)*log p ≤ log R*(1+selbergCoeff (gramSupport R R) p) := by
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
  have base := (G13.full_gram R hR.le).1
  let w := selbergCoeff (gramSupport R R) p
  have h : |w| *log R ≤ 1.00001*(log R-log p+1.48) :=
    (mul_le_mul_of_nonneg_left base (abs_nonneg w)).trans
      ((primeCoeff_gram R R p prime hR).trans (mul_le_mul factor up pos (by norm_num)))
  have neg := mul_le_mul_of_nonneg_right (neg_le_abs w) hr.le
  change _ ≤ log R*(1+w)
  linarith only [neg, h, rel, large]

private theorem covers {A B C t w : ℝ} (hA : 0<A) (hB : 0≤B) (hn : 0≤t)
    (fee : C*A^2 ≤ B*(94/100)^2) (hw : (94/100)*t ≤ A*w) :
    C*t^2 ≤ B*w^2 := by
  apply le_of_mul_le_mul_left (a:=A^2) _ (sq_pos_of_pos hA)
  calc _ = (C*A^2)*t^2 := by ring
       _ ≤ (B*(94/100)^2)*t^2 := mul_le_mul_of_nonneg_right fee (sq_nonneg _)
       _ = B*((94/100)*t)^2 := by ring
       _ ≤ B*(A*w)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hB
       _ = _ := by ring

/-- On the indicated wide band each marked factor is absorbed into the primary
square; the lower cutoff z can be much smaller than its support radius R. -/
theorem fullAbsorbs (k : Greaves) (q : ℕ) (valid : k.Valid) (hq : 0<q) (R rho : ℝ)
    (rpos : 0<rho) (hR : 1<R) (scale : log R = rho*log k.D)
    (hz : 0<k.z) (zbig : 28≤log k.z) (relative : log R ≤ 5*log k.z)
    (curve : k.curve=1) (fee : 9*(k.U-1/3)*rho^2 ≤ (k.W-k.w q)*(94/100)^2) :
    ∀ b, remainingMarks k q (gramSupport R R) b = 0 := by
  intro b
  unfold remainingMarks
  apply sum_eq_zero
  intro p hm
  obtain ⟨hpm,hzp,hcut⟩ := mem_filter.mp hm
  have pp := Nat.prime_of_mem_primeFactors hpm
  have cpos : 0 ≤ k.W-k.w q := sub_nonneg.mpr (min_le_left _ _)
  have paid : k.w p ≤ (k.W-k.w q)*(1+(if p∈gramSupport R R then selbergCoeff (gramSupport R R) p else 0))^2 := by
    by_cases hs : p∈gramSupport R R
    · rw [ite_eq_left hs]
      have hinside : (p:ℝ)<R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hs).1)
      have plog := log_le_log hz hzp
      have hslope := fullDiscount pp hR hinside (zbig.trans plog) (by linarith only [relative, plog])
      have ld := log_pos valid.base
      have scaled : (94/100)*(log p/log k.D) ≤ rho*(1+selbergCoeff (gramSupport R R) p) := by
        rw [←mul_div_assoc,div_le_iff₀ ld]
        rw [scale] at hslope
        linarith only [hslope]
      have hw : k.w p ≤ k.curve*9*(k.U-1/3)*(log p/log k.D)^2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [curve,one_mul] at hw
      exact hw.trans (covers rpos cpos (div_nonneg (by linarith only [zbig,plog]) ld.le) fee scaled)
    · rw [ite_eq_right hs,add_zero,one_pow,mul_one]
      linarith only [twice_mark_weight_le k valid.base valid.balance p q pp.pos hq hzp hcut,cpos]
  rw [max_eq_left (sub_nonpos.mpr paid),zero_mul]

#print axioms fullDiscount
#print axioms fullAbsorbs
end
end K1Next.Wide
