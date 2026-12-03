import S9High.Cofactor
namespace LegendreP2.Proofs.RestrictedCofactor
open LegendreP2.Skeleton LegendreInputs Finset LegendreP2.Interval
open private mem_lt from LegendreP2.Proofs.G28.RestrictedPrice
set_option maxHeartbeats 0

/-- A lower bound for all primes in the interval, with both endpoint errors retained. -/
theorem harmonic_lower (pe : PrimeEstimates) (a b E : ℝ) (tier : G28.GramTier a E) (ab : a ≤ b) :
    Real.log b - Real.log a - E/2/a^3 - E/2/b^3 ≤
      ∑ t ∈ LegendreInputs.primesLT (Real.exp b) \ LegendreInputs.primesLT (Real.exp a), (t:ℝ)⁻¹ := by
  have sub : LegendreInputs.primesLT (Real.exp a) ⊆ LegendreInputs.primesLT (Real.exp b) := by
    intro p hp
    exact mem_lt.mpr ⟨(mem_lt.mp hp).1.trans_le (Real.exp_le_exp.mpr ab),(mem_lt.mp hp).2⟩
  rw [sum_sdiff_eq_sub sub]
  change _ ≤ LegendreInputs.Hleft (Real.exp b)-LegendreInputs.Hleft (Real.exp a)
  have bound (t : ℝ) (at' : a ≤ t) : |LegendreInputs.Hleft (Real.exp t)-(Real.log t+LegendreInputs.mertensConstant)| ≤ E/2/t^3 := by
    rcases tier with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · simpa only [LegendreInputs.center,Real.log_exp,show (0.42:ℝ)/2=21/100 by norm_num] using
        pe.h23 _ (Real.exp_le_exp.mpr (h.trans at'))
    · simpa only [LegendreInputs.center,Real.log_exp,show (2:ℝ)/2=1 by norm_num] using
        pe.h11 _ (Real.exp_le_exp.mpr (h.trans at'))
  linarith only [(abs_le.mp (bound a le_rfl)).2,(abs_le.mp (bound b ab)).1]

/-- Add one interval of forbidden primes to the actual cut, paying the cofactor only once. -/
theorem interval_gap (pe : PrimeEstimates) (U C D a b E g h : ℝ) (tier : G28.GramTier a E)
    (ab : a ≤ b) (start : C ≤ Real.exp a) (small : D ≤ C) (d0 : 0 ≤ D)
    (fits : D*Real.exp b ≤ U) (g0 : 0 ≤ g) (dg : g ≤ gram (gramSupport D D))
    (mass : h ≤ Real.log b - Real.log a - E/2/a^3 - E/2/b^3) :
    gram (gramSupport U C) + g*h ≤ gram (gramSupport U (Real.exp b)) := by
  let P := LegendreInputs.primesLT (Real.exp b) \ LegendreInputs.primesLT (Real.exp a)
  have points (t : ℕ) (ht : t ∈ P) : t.Prime ∧ Real.exp a ≤ t ∧ (t:ℝ) < Real.exp b := by
    obtain ⟨cap,lower⟩ := mem_sdiff.mp ht
    obtain ⟨size,pr⟩ := mem_lt.mp cap
    exact ⟨pr,le_of_not_gt (fun bad => lower (mem_lt.mpr ⟨bad,pr⟩)),size⟩
  have bound := rectangle_gap U C (Real.exp b) D P (fun t ht =>
    ⟨(points t ht).1,start.trans (points t ht).2.1,
      (mul_le_mul_of_nonneg_left (points t ht).2.2.le d0).trans fits⟩) small
    (start.trans (Real.exp_le_exp.mpr ab)) (fun t ht => (points t ht).2.2)
  have nums : h ≤ ∑ t ∈ P, (t:ℝ)⁻¹ := mass.trans (harmonic_lower pe a b E tier ab)
  have non : 0 ≤ ∑ t ∈ P, (t:ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
  exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left nums g0).trans
    (mul_le_mul_of_nonneg_right dg non))).trans bound

/-- A lower credit for the excluded divisor mass improves the actual Selberg coefficient. -/
theorem coeff_after_gap (R C : ℝ) (p : ℕ) (prime : p.Prime) (r1 : 1 < R) (pR : (p:ℝ) ≤ R)
    (I G L H : ℝ) (infl : (p:ℝ)/((p:ℝ)-1) ≤ I) (gpos : 0<G)
    (primary : G ≤ gram (gramSupport R C)) (logarithm : Real.log R - Real.log p ≤ L)
    (credit : gram (gramSupport (R/p) C)+H ≤ gram (gramSupport (R/p) (R/p))) :
    1 - I*(L+1.48-H)/G ≤ 1+selbergCoeff (gramSupport R C) p := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr prime.pos
  have pp1 : 1 < (p:ℝ) := by exact_mod_cast prime.one_lt
  have ip : 0 ≤ (p:ℝ)/((p:ℝ)-1) := div_nonneg pp.le (by linarith)
  have g0 : 0 ≤ gram (gramSupport (R/p) C) := Finset.sum_nonneg (fun _ _ => by positivity)
  have upper := (G13.full_gram (R/p) ((one_le_div pp).mpr pR)).2.1
  rw [Real.log_div (zero_lt_one.trans r1).ne' pp.ne'] at upper
  have co : gram (gramSupport (R/p) C) ≤ L+1.48-H := by linarith only [logarithm,credit,upper]
  have actual := primeCoeff_restricted R C p prime r1
  have hh := (mul_le_mul_of_nonneg_left primary (abs_nonneg _)).trans
    (actual.trans (mul_le_mul infl co g0 (ip.trans infl)))
  have h := (le_div_iff₀ gpos).mpr hh
  linarith only [neg_abs_le (selbergCoeff (gramSupport R C) p),h]

#print axioms interval_gap
#print axioms coeff_after_gap
end LegendreP2.Proofs.RestrictedCofactor
