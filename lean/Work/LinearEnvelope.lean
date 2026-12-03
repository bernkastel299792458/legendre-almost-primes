import PairWide

namespace LegendreP2.Proofs.S9Linear
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA

/-- Tangency to the square and the linear branch of the Greaves weight give an
affine upper bound. It suffices to check its two endpoints. -/
theorem tangent {x l h ell V K t A B D w lam : ℝ}
    (xl : l ≤ x) (xh : x ≤ h) (kw : w ≤ x/ell-V)
    (kc : 0 ≤ K) (tc : 0 ≤ t) (dc : 0 ≤ D) (lower : A+B*x ≤ 1+lam)
    (left : l/ell-V-K*(2*t*(A+B*l)-t^2) ≤ D)
    (right : h/ell-V-K*(2*t*(A+B*h)-t^2) ≤ D) :
    max 0 (w-K*(1+lam)^2) ≤ D := by
  have tr : 2*t*(A+B*x)-t^2 ≤ (1+lam)^2 := by
    nlinarith only [sq_nonneg (1+lam-t), mul_nonneg tc (sub_nonneg.mpr lower)]
  have aux (y : ℝ) : y/ell-V-K*(2*t*(A+B*y)-t^2) =
      (1/ell-2*K*t*B)*y+(-V-K*(2*t*A-t^2)) := by ring
  rw [aux] at left right
  have mid : x/ell-V-K*(2*t*(A+B*x)-t^2) ≤ D := by
    rw [aux]
    by_cases inc : 0 ≤ 1/ell-2*K*t*B
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left xh inc) _).trans right
    · exact (add_le_add_left (mul_le_mul_of_nonpos_left xl (le_of_not_ge inc)) _).trans left
  exact max_le dc ((sub_le_sub kw (mul_le_mul_of_nonneg_left tr kc)).trans mid)

theorem facts {r : BandRow} {n q p R : ℕ} {E V G zBase rho logHi : ℝ}
    (pr : p ∈ pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q)
    (hE : 0 < E) (hl : E ≤ (r.tau:ℝ)*logX n)
    (hv : V = r.V) (hr : 1 < (R:ℝ)) (hg : 0 < G)
    (hg' : G ≤ gram (gramSupport (R:ℝ) R)) (rlog : Real.log R ≤ logHi)
    (zp : 1 < zBase) (pf : zBase ≤ p) (rh : 1 ≤ rho) (fr : zBase ≤ rho*(zBase-1)) :
    (r.kernel n).w p ≤ Real.log p/E-V ∧
    (1-rho*(logHi+1.48)/G)+(rho/G)*Real.log p ≤ 1+selbergCoeff (gramSupport (R:ℝ) R) p := by
  have pp := (Finset.mem_filter.mp pr).2.1
  have p1 : 1 < (p:ℝ) := zp.trans_le pf
  have sm : (p:ℝ) < R := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (show p ∈ gramSupport (R:ℝ) R from (Finset.mem_filter.mp pr).1)).1)
  have rat : (p:ℝ)/((p:ℝ)-1) ≤ rho := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [fr, mul_nonneg (sub_nonneg.mpr rh) (sub_nonneg.mpr pf)]
  constructor
  · subst V
    calc
      _ ≤ Real.log p / Real.log (r.kernel n).D - (r.V:ℝ) :=
        (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ _ := by
        change Real.log p / Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _ ≤ _
        rw [Real.log_exp]
        exact sub_le_sub_right (div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hE hl) _
  · have H := Q7.one_add_coeff_ge (R:ℝ) R p pp hr sm.le rho rat G hg hg' (logHi-Real.log p)
      (sub_le_sub_right rlog _)
    exact le_trans (by ring_nf; rfl) H
end LegendreP2.Proofs.S9Linear
