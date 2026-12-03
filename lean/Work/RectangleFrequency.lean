import LegendreP2.Proofs.H28.FreqGEMonomials
import LegendreP2.Proofs.G19.Weighted
import LegendreP2.Proofs.G19.Spacing

namespace ClosedCusp.Rectangle
open LegendreP2.Skeleton LegendreP2.Proofs H28 Finset Real
open scoped BigOperators
noncomputable section

def mono (U V p q : ℝ) := U^p*V^q
def fixed (U V A B D : ℝ) := A*B*Real.sqrt D*mono U V 1 (1/2) + A*B*Real.sqrt (5/2)*mono U V (1/2) 1
def decreasing (U V X L A B : ℝ) := A*B*Real.sqrt (2*L/Real.pi)/Real.sqrt X*mono U V (3/2) (3/2)
def growing (U V XH A B : ℝ) := A*B*Real.sqrt (20/Real.sqrt 2)*XH^(1/4:ℝ)*mono U V (1/4) (3/4)

theorem uniform (U V X H L A B D : ℝ) (hu : 0 < U) (hv : 0 < V) (hx : 0 < X) (hh : 0 ≤ H)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B) (k : ℕ) (hk : 1 ≤ k) (y : ℝ) (hy : y ∈ Set.Icc X (X+H)) :
    geFourTerms (mono U V) ((k:ℝ)*y) L A B B D ≤ fixed U V A B D +
    decreasing U V X L A B*(k:ℝ)^(-(1/2):ℝ) + growing U V (X+H) A B*(k:ℝ)^(1/4:ℝ) := by
  have kk : 0 < (k:ℝ) := by exact_mod_cast hk
  have yy := hx.trans_le hy.1
  have s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy.1 kk.le)
  have bounds := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos kk hx)) s
  have quarter := Real.rpow_le_rpow (mul_nonneg kk.le yy.le) (mul_le_mul_of_nonneg_left hy.2 kk.le) (by norm_num : (0:ℝ)≤1/4)
  rw [Real.sqrt_mul kk.le X] at bounds
  rw [Real.mul_rpow kk.le (show 0≤X+H by linarith)] at quarter
  have P := mul_le_mul_of_nonneg_left bounds (show 0 ≤ A*B*Real.sqrt (2*L/Real.pi)*mono U V (3/2) (3/2) by unfold mono; positivity)
  have R := mul_le_mul_of_nonneg_left quarter (show 0 ≤ A*B*Real.sqrt (20/Real.sqrt 2)*mono U V (1/4) (3/4) by unfold mono; positivity)
  unfold geFourTerms fixed decreasing growing
  rw [Real.rpow_neg kk.le, ← Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul] at P R ⊢
  linarith only [P,R]

/-- The same estimate handles every allowed complex reweighting on every
translated phase in the frequency-majorant definition. -/
theorem majorant (I J : Finset ℕ) (f h : ℕ → ℝ) (U V X H L A B D : ℝ)
    (hu : 0 < U) (hv : 1 ≤ V) (hx : 0 < X) (hh : 0 ≤ H) (hl : 0 ≤ L)
    (a0 : 0 ≤ A) (b0 : 0 ≤ B) (d0 : 0 ≤ D)
    (outside : I ⊆ fullAxis (U/2) U) (inside : ∀ v ∈ J, V/2 < (v:ℝ) ∧ (v:ℝ) ≤ V)
    (logcap : 1+Real.log (2*V+2) ≤ L) (card : ((fullAxis (U/2) U).card:ℝ) ≤ D*U)
    (count : (J.card:ℝ) ≤ V) (energyU : (∑ i ∈ I, f i ^2) ≤ A^2*U)
    (energyV : (∑ v ∈ J, h v ^2) ≤ B^2*V) :
    FrequencyMajorant I J f h X H (fun k => fixed U V A B D + decreasing U V X L A B*(k:ℝ)^(-(1/2):ℝ) +
      growing U V (X+H) A B*(k:ℝ)^(1/4:ℝ)) := by
  intro k hk y hy a b af bh
  have vp : 0 < V := by linarith
  have yp : 0 < (k:ℝ)*y := mul_pos (by exact_mod_cast hk) (hx.trans_le hy.1)
  have eA : (∑ i ∈ I, |‖a i‖|^2) ≤ A^2*U := by
    simp only [abs_of_nonneg (norm_nonneg _)]
    exact (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (af i hi) 2)).trans energyU
  have eB : (∑ j ∈ J, |‖b j‖|^2) ≤ B^2*V := by
    simp only [abs_of_nonneg (norm_nonneg _)]
    exact (sum_le_sum (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (bh j hj) 2)).trans energyV
  have jpos (v : ℕ) (vj : v ∈ J) : 0 < v := by
    have pos := (show 0 < V/2 by positivity).trans (inside v vj).1
    exact_mod_cast pos
  have initial : ‖singleSum I J a b ((k:ℝ)*y)‖ ≤ spacingNorm I J (fun i => ‖a i‖) (fun j => ‖b j‖) (U/2) U ((k:ℝ)*y) := by
    apply Real.le_sqrt_of_sq_le
    have h := G19.weightedSingle_bound G19.spacing_bound (U/2) U ((k:ℝ)*y) I J a b (by positivity) (by linarith) yp outside jpos
    simpa only [abs_of_nonneg (norm_nonneg _)] using h
  have bound := geDyadicBox I J (fun i => ‖a i‖) (fun j => ‖b j‖) U V ((k:ℝ)*y) L A B B D hu hv yp hl d0 inside logcap card eA eB
    (boxFirstMoment _ _ _ _ vp.le b0 count eB)
  apply (initial.trans bound).trans
  rw [geRootMonomials _ _ _ _ _ _ _ _ hu vp yp hl a0 b0 b0 d0]
  exact uniform U V X H L A B D hu vp hx hh hl a0 b0 k hk y hy

#print axioms majorant
end
end ClosedCusp.Rectangle
