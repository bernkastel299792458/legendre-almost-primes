import SharpDiscount
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
noncomputable section
set_option maxHeartbeats 1500000
private theorem generalCovers {A B C t w alpha : ℝ} (apos : 0 ≤ alpha) (hA : 0<A) (hB : 0≤B) (hn : 0≤t)
    (fee : C*A^2 ≤ B*alpha^2) (hw : alpha*t ≤ A*w) :
    C*t^2 ≤ B*w^2 := by
  apply le_of_mul_le_mul_left (a:=A^2) _ (sq_pos_of_pos hA)
  calc _ = (C*A^2)*t^2 := by ring
       _ ≤ (B*alpha^2)*t^2 := mul_le_mul_of_nonneg_right fee (sq_nonneg _)
       _ = B*(alpha*t)^2 := by ring
       _ ≤ B*(A*w)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hB
       _ = _ := by ring

/-- On the indicated wide band each marked factor is absorbed into the primary
square; the lower cutoff z can be much smaller than its support radius R. -/
theorem sharperAbsorbs (k : Greaves) (q : ℕ) (valid : k.Valid) (hq : 0<q) (R rho alpha : ℝ)
    (rpos : 0<rho) (hR : 1<R) (scale : log R = rho*log k.D)
    (hz : 0<k.z) (zbig : 28≤log k.z) (relative : log R ≤ 5*log k.z)
    (curve : k.curve=1) (apos : 0 ≤ alpha)
    (reg : (alpha=0.97 ∧ 60 ≤ log R) ∨ (alpha=0.98 ∧ 100 ≤ log R)) (fee : 9*(k.U-1/3)*rho^2 ≤ (k.W-k.w q)*alpha^2) :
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
      have hslope := sharpDiscount pp hR hinside (zbig.trans plog) (by linarith only [relative, plog]) reg
      have ld := log_pos valid.base
      have scaled : alpha*(log p/log k.D) ≤ rho*(1+selbergCoeff (gramSupport R R) p) := by
        rw [←mul_div_assoc,div_le_iff₀ ld]
        rw [scale] at hslope
        linarith only [hslope]
      have hw : k.w p ≤ k.curve*9*(k.U-1/3)*(log p/log k.D)^2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [curve,one_mul] at hw
      exact hw.trans (generalCovers apos rpos cpos (div_nonneg (by linarith only [zbig,plog]) ld.le) fee scaled)
    · rw [ite_eq_right hs,add_zero,one_pow,mul_one]
      linarith only [twice_mark_weight_le k valid.base valid.balance p q pp.pos hq hzp hcut,cpos]
  rw [max_eq_left (sub_nonpos.mpr paid),zero_mul]


#print axioms sharperAbsorbs
end
end K1Next.Wide
