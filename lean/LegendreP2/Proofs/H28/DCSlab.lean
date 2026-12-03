import LegendreP2.Proofs.G28.OddRates
import LegendreP2.Proofs.G28.PrimeBlockCount
import LegendreP2.Proofs.G28.RestrictedSlab
import LegendreP2.Proofs.G21.Band
import LegendreP2.Proofs.G28.TightRow
import LegendreP2.Proofs.H28.Interfaces

/-! S7 FOURIER_PROOF, the constant-frequency tariff shared by both square
layouts. The phase and reciprocal-radius factors use directed endpoints. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def primeRate (lo a b : ℚ) :=
  min (b/a-1+(42/100)/(lo*a)^3) (63/50/(lo*b))

theorem rateCeiling (h : LegendreInputs.PrimeEstimates) (e ell a b : ℝ)
    (he : 0 < e) (hl : e ≤ ell) (ha : 0 < a) (hab : a ≤ b) (ht : 23 ≤ e*a) :
    (((LegendreInputs.primesLT (Real.exp (ell*b))).filter (fun q : ℕ => Real.exp (ell*a) ≤ (q:ℝ))).card : ℝ) ≤
    Real.exp (ell*b)*min (b/a-1+(42/100)/(e*a)^3) (63/50/(e*b)) := by
  apply (expBlock_qnorm h e ell a b he hl ha hab ht).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact min_le_min (add_le_add_left (Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)) _) le_rfl

theorem normalizedDC (L hi τ b rad A qRate coef g cap E : ℝ) (K : ℕ)
    (hL : 0 < L) (hτ : 0 < τ) (hhi : L ≤ hi) (hA : 0 ≤ A)
    (hq : 0 ≤ qRate) (hc : 0 ≤ coef) (hE : Real.exp ((τ*(b+2*rad)-1/2)*L) ≤ E)
    (budget : A*qRate*coef*(τ*hi)*E ≤ 2*cap*(g^2*(K+1:ℝ))) :
    (A*(Real.exp (τ*L*b)*qRate))*(coef*(Real.exp (rad*(τ*L)))^2) ≤
      (2*Real.exp (L/2)/(τ*L)*cap)*(g^2*(K+1:ℝ)) := by
  have ell : 0 < τ*L := mul_pos hτ hL
  have exponent : Real.exp (τ*L*b)*(Real.exp (rad*(τ*L)))^2 =
      Real.exp (L/2)*Real.exp ((τ*(b+2*rad)-1/2)*L) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have p0 : 0 ≤ A*qRate*coef := by positivity
  have localFee : (A*qRate*coef*(τ*L))*Real.exp ((τ*(b+2*rad)-1/2)*L) ≤
      2*cap*(g^2*(K+1:ℝ)) := by
    apply le_trans _ budget
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi hτ.le) p0)
      hE (Real.exp_pos _).le (by have := hL.le.trans hhi; positivity)
  have m := mul_le_mul_of_nonneg_left localFee (Real.exp_pos (L/2)).le
  rw [show (A*(Real.exp (τ*L*b)*qRate))*(coef*(Real.exp (rad*(τ*L)))^2) =
      (A*qRate*coef)*(Real.exp (τ*L*b)*(Real.exp (rad*(τ*L)))^2) by ring,exponent]
  calc
    _ = (Real.exp (L/2)*((A*qRate*coef*(τ*L))*Real.exp ((τ*(b+2*rad)-1/2)*L)))/(τ*L) := by
      apply (eq_div_iff ell.ne').2
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right m ell.le).trans_eq (by ring)

/-- Remove the common exterior-prime weight from a positive norm. -/
theorem outerWeights (r : BandRow) (n : ℕ) (b : OuterBlock) (hk : (r.kernel n).Valid)
    (lo : 0 ≤ b.lo) :
    (∑ q ∈ blockPrimes r n b, |squareWeight r n 1 q|) ≤
      (oddAmplitude r b.lo:ℝ)*((blockPrimes r n b).card:ℝ) := by
  let s : AbelStep := ⟨b.lo,b.hi,0,0,0⟩
  calc
    _ ≤ ∑ _q ∈ blockPrimes r n b, (oddAmplitude r b.lo:ℝ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨mem,left⟩ := mem_filter.mp hq
      have pos := (Nat.mem_primesBelow.mp mem).2.pos
      have nn : 0 ≤ (r.kernel n).W - (r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
      simpa only [squareWeight, Rat.cast_one, mul_one,abs_of_nonneg nn] using amplitude_le r n q s hk pos lo left
    _ = _ := by simp [mul_comm]

#print axioms rateCeiling
#print axioms normalizedDC
#print axioms outerWeights
end
end LegendreP2.Proofs.H28
