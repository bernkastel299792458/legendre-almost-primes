import LegendreP2.Greaves.Pointwise

/-! # The full bad-square correction

S1 WEIGHTS §§1–3 first subtracts the entire available mass on a bad
square. Its corrected weight is dominated by the refinement before (6a).
-/
namespace LegendreP2.Greaves
noncomputable section
open Classical

def Params.Hcoarse (P : Params) (m : ℕ) : ℝ :=
  P.H m - (if Rough m P.z ∧ P.bad m then P.W else 0)

#check (∀ (P : Params) (m : ℕ), P.Hcoarse m ≤ P.Hcorr m)
#check (∀ (P : Params) (_ : P.Admissible) {m : ℕ} (_ : 0 < m)
  (_ : (m : ℝ) < P.D ^ P.g) (_ : Rough m P.z),
  P.Hcoarse m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0))

/-- The full correction charges at least the least-factor correction. -/
theorem hcoarse_le_hcorr (P : Params) (m : ℕ) : P.Hcoarse m ≤ P.Hcorr m := by
  unfold Params.Hcoarse Params.Hcorr Params.penalty
  by_cases hb : Rough m P.z ∧ P.bad m
  · simp only [ite_eq_left hb]
    exact sub_le_sub_left (P.w_le_W m.minFac) _
  · simp only [ite_eq_right hb, le_refl]

theorem hcoarse_le (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hend : (m : ℝ) < P.D ^ P.g) (hs : Rough m P.z) :
    P.Hcoarse m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) :=
  (hcoarse_le_hcorr P m).trans (hcorr_le P h hm hend hs)

#print axioms hcoarse_le_hcorr
#print axioms hcoarse_le

end
end LegendreP2.Greaves
