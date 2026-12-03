import RestrictedDiscount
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

theorem absorbsRestricted (k : Greaves) (q : ℕ) (valid : k.Valid) (hq : 0<q)
    (R C rad gain alpha a ell ell0 : ℝ) (hR : 1<R) (scale : log R = rad*ell)
    (hz : 0<k.z) (zbig : 28 ≤ log k.z) (zr : log k.z=a*ell)
    (ld : log k.D=ell) (ele : ell0≤ell) (ep : 0<ell0)
    (den : (rad+gain)*ell ≤ gram (gramSupport R C))
    (rp : 0<rad+gain) (ap : 0≤alpha) (au : alpha≤1)
    (test : 1.481 ≤ ((1-alpha)*a+gain-0.00001*rad)*ell0)
    (curve : k.curve=1)
    (fee : 9*(k.U-1/3)*(rad+gain)^2 ≤ (k.W-k.w q)*alpha^2) :
    ∀ b, remainingMarks k q (gramSupport R C) b = 0 := by
  intro b
  unfold remainingMarks
  apply sum_eq_zero
  intro p hm
  obtain ⟨hpm,hzp,hcut⟩ := mem_filter.mp hm
  have pp := Nat.prime_of_mem_primeFactors hpm
  have cpos : 0 ≤ k.W-k.w q := sub_nonneg.mpr (min_le_left _ _)
  have paid : k.w p ≤ (k.W-k.w q)*(1+(if p∈gramSupport R C then selbergCoeff (gramSupport R C) p else 0))^2 := by
    by_cases hs : p∈gramSupport R C
    · rw [ite_eq_left hs]
      have hinside : (p:ℝ)<R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hs).1)
      have plog := log_le_log hz hzp
      have scaled := restrictedDiscount pp hR hinside (zbig.trans plog)
        (zr ▸ plog) ele ep scale rp den ap au test
      have hw : k.w p ≤ k.curve*9*(k.U-1/3)*(log p/log k.D)^2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [curve,one_mul] at hw
      exact by
        rw [ld] at hw
        exact hw.trans (generalCovers ap rp cpos (div_nonneg (by linarith only [zbig,plog]) (ep.trans_le ele).le) fee scaled)
    · rw [ite_eq_right hs,add_zero,one_pow,mul_one]
      linarith only [twice_mark_weight_le k valid.base valid.balance p q pp.pos hq hzp hcut,cpos]
  rw [max_eq_left (sub_nonpos.mpr paid),zero_mul]


#print axioms absorbsRestricted
end
end K1Next.Wide
