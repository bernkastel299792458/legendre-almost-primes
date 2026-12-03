import LegendreP2.Proofs.H28.FreqGEBox
import LegendreP2.Proofs.H28.FreqGeometry

/-! S7 F-SQ. Geometric monomials at the upper endpoints, with a separate
coefficient for a true inner first moment. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def geFourTerms (g : ℝ → ℝ → ℝ) (Y L A B C D : ℝ) :=
  A*B*Real.sqrt D*g 1 (1/2) +
  A*C*Real.sqrt (5/2)*g (1/2) 1 +
  A*B*Real.sqrt (2*L/Real.pi)/Real.sqrt Y*g (3/2) (3/2) +
  A*C*Real.sqrt (20/Real.sqrt 2)*Y^(1/4:ℝ)*g (1/4) (3/4)

theorem geRootMonomials (U V Y L A B C D : ℝ) (hu : 0 < U) (hv : 0 < V)
    (hy : 0 < Y) (hl : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    geRootTerms U V Y L A B C D = geFourTerms (fun p q => U^p*V^q) Y L A B C D := by
  unfold geRootTerms geFourTerms
  have v3 : V^(3/2:ℝ) = V*Real.sqrt V := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hv,Real.rpow_one,Real.sqrt_eq_rpow]
  congr 1
  · congr 1
    · congr 1
      · apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
        simp only [mul_pow,Real.rpow_one,← Real.sqrt_eq_rpow,Real.sq_sqrt hv.le,Real.sq_sqrt hd]
        ring
      · apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
        simp only [mul_pow,Real.rpow_one,← Real.sqrt_eq_rpow,Real.sq_sqrt hu.le,
          Real.sq_sqrt (by norm_num : 0 ≤ (5/2:ℝ))]
        ring
    · apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      simp only [mul_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*L/Real.pi),
        Real.sq_sqrt hy.le,← Real.rpow_mul_natCast hu.le,← Real.rpow_mul_natCast hv.le]
      norm_num
      ring
  · apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 20/Real.sqrt 2),
      ← Real.rpow_mul_natCast hu.le,← Real.rpow_mul_natCast hv.le,← Real.rpow_mul_natCast hy.le]
    norm_num
    rw [v3,← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hy.le,Real.sqrt_mul hu.le]
    field_simp [(Real.sqrt_pos.mpr hu).ne',(Real.sqrt_pos.mpr hv).ne']
    ring_nf
    simp only [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]

#print axioms geRootMonomials
end
end LegendreP2.Proofs.H28
