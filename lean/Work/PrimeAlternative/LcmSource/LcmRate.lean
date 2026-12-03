import PrimeAlternative.LcmSource.LcmSeries
import LegendreP2.Proofs.H28.FreqGEParameters

/-! U2t F-SQ. Recombine the four separately checked spatial terms
and bound the frequency rate at either of the two physical endpoints. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def lcmCoeffVector (g : LcmGrant) (A T R : ℝ) (i : Fin 4) :=
  A*(lcmScale4 i:ℝ)*lcmMonomial g.swap T R ((lcmP4 i:ℝ)/4) ((lcmQ4 i:ℝ)/4)*(g.term i).factor

private def rawCoef (L : ℝ) : Fin 4 → ℝ := ![1,Real.sqrt (5/2),Real.sqrt (2*L/Real.pi),Real.sqrt (20/Real.sqrt 2)]
private def rawSparse (swap : Bool) (ρ : ℝ) (i : Fin 4) :=
  if swap && (i==1 || i==3) then ρ else Real.sqrt ρ

private theorem rawFour (f : ℝ → ℝ → ℝ) (Y L A ρ : ℝ) (yp : 0<Y) (swap : Bool) :
    geFourTerms f Y L A (Real.sqrt ρ) (if swap then ρ else Real.sqrt ρ) 1 =
      ∑ i : Fin 4, A*(rawCoef L i*rawSparse swap ρ i*f ((lcmP4 i:ℝ)/4) ((lcmQ4 i:ℝ)/4))*
        Y^(lcmPhi4 i:ℝ) := by
  have inv : Y^(-(1/2):ℝ) = (Real.sqrt Y)⁻¹ := by rw [Real.rpow_neg yp.le,Real.sqrt_eq_rpow]
  cases swap <;>
    norm_num [geFourTerms,rawCoef,rawSparse,lcmP4,lcmQ4,lcmPhi4,Fin.sum_univ_succ,inv,div_eq_mul_inv] <;> ring

theorem lcmFourGrid (g : LcmGrant) (T R Y L A : ℝ) (P D : Finset ℕ)
    (tp : 0<T) (rp : 0<R) (yp : 0<Y) (lp : 0≤L) (ap : 0≤A)
    (rho : 0≤g.rho) (sr : 0≤g.rootRho) (root : g.rho≤g.rootRho^2)
    (inv0 : 0≤g.inverse) (inv : 2*L ≤ 3*(g.inverse:ℝ)^2)
    (qCut : P ⊆ range g.depth) (mCut : D ⊆ range g.shape.boxes.size)
    (shape : g.shape.check) (tests : ∀ i, g.spatialCheck i) :
    lcmGridBill g.swap T R Y L A g.rho (fun j => ((g.shape.norm j).height:ℝ)) P D ≤
      ∑ i : Fin 4, lcmCoeffVector g A T R i*Y^(lcmPhi4 i:ℝ) := by
  let f := lcmGridMonomial g.swap T R (fun j => ((g.shape.norm j).height:ℝ)) P D
  have hp (j : ℕ) (hj : j ∈ D) : 0 ≤ ((g.shape.norm j).height:ℝ) := by
    exact_mod_cast (shape.2.2.2 ⟨j,mem_range.mp (mCut hj)⟩).1.1
  have rho0 : (0:ℝ)≤g.rho := by exact_mod_cast rho
  have sq : Real.sqrt (g.rho:ℝ) ≤ g.rootRho := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast sr,by exact_mod_cast root⟩
  have f0 (p q : ℝ) : 0 ≤ f p q := by
    apply sum_nonneg; intro i _; apply sum_nonneg; intro j hj
    apply mul_nonneg (hp j hj)
    cases es : g.swap <;> dsimp [lcmMonomial] <;> apply mul_nonneg <;> apply Real.rpow_nonneg <;>
      exact div_nonneg (by positivity) (by positivity)
  have c1 : Real.sqrt (5/2) ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have c2 : Real.sqrt (2*L/Real.pi) ≤ (g.inverse:ℝ) := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast inv0,
    (div_le_iff₀ Real.pi_pos).mpr (inv.trans ((mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (sq_nonneg _)).trans_eq (mul_comm ..)))⟩
  have c3 : Real.sqrt (20/Real.sqrt 2) ≤ (4:ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ (by positivity)).mpr ?_⟩
    have b : (5/4:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [b]
  have cBound (i : Fin 4) : rawCoef L i ≤ (g.coef i:ℝ) := by
    fin_cases i <;> norm_num [rawCoef,LcmGrant.coef] at c1 c2 c3 ⊢ <;> assumption
  have sBound (i : Fin 4) : rawSparse g.swap g.rho i ≤ (g.sparse i:ℝ) := by
    unfold rawSparse LcmGrant.sparse
    split <;> first | exact le_rfl | exact sq
  have cpos (i : Fin 4) : 0≤g.coef i := by fin_cases i <;> norm_num [LcmGrant.coef] <;> assumption
  have spos (i : Fin 4) : 0≤g.sparse i := by unfold LcmGrant.sparse; split <;> assumption
  have raw0 (i : Fin 4) : 0≤rawSparse g.swap g.rho i := by unfold rawSparse; split <;> positivity
  rw [lcmGridTerms _ _ _ _ _ _ _ _ _ _ tp rp yp lp ap rho0 hp,rawFour _ _ _ _ _ yp]
  apply sum_le_sum; intro i _
  have level := lcmSeriesTerm g T R P D i tp.le rp.le qCut mCut shape (tests i) (spos i) (cpos i)
  have a := (mul_le_mul_of_nonneg_right (mul_le_mul (cBound i) (sBound i) (raw0 i)
    (by exact_mod_cast cpos i)) (f0 ((lcmP4 i:ℝ)/4) ((lcmQ4 i:ℝ)/4))).trans level
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg yp.le _)
  exact (mul_le_mul_of_nonneg_left a ap).trans_eq (by unfold lcmCoeffVector; ring)

theorem lcmEndpointRate (B : Fin 4 → ℝ) (X H y : ℝ) (k : ℕ) (kp : 0<k)
    (xp : 0<X) (lo : X≤y) (hi : y≤X+H) (bp : ∀ i, 0≤B i) :
    (∑ i : Fin 4, B i*((k:ℝ)*y)^(lcmPhi4 i:ℝ)) ≤ (geEndpointBill B X H).rate k := by
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have yr := xp.trans_le lo
  have a := Real.rpow_le_rpow_of_nonpos xp lo (by norm_num : -(1/2:ℝ)≤0)
  have b := Real.rpow_le_rpow yr.le hi (by norm_num : 0≤(1/4:ℝ))
  have four : (k:ℝ)^(1/4:ℝ)=Real.sqrt (Real.sqrt k) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul kr.le]; norm_num
  rw [Fin.sum_univ_four]
  rw [show (lcmPhi4 0:ℝ)=0 by norm_num [lcmPhi4],show (lcmPhi4 1:ℝ)=0 by norm_num [lcmPhi4],
    show (lcmPhi4 2:ℝ)=-(1/2) by norm_num [lcmPhi4],show (lcmPhi4 3:ℝ)=1/4 by norm_num [lcmPhi4]]
  simp only [Real.rpow_zero,mul_one]
  simp only [Real.mul_rpow kr.le yr.le,show (-1/2:ℝ)=-(1/2) by ring,
    Real.rpow_neg yr.le,Real.rpow_neg kr.le,Real.rpow_neg xp.le,← Real.sqrt_eq_rpow] at a ⊢
  have af := mul_le_mul_of_nonneg_left a (mul_nonneg (bp 2) (inv_nonneg.mpr (Real.sqrt_nonneg (k:ℝ))))
  have bf := mul_le_mul_of_nonneg_left b (mul_nonneg (bp 3) (Real.sqrt_nonneg (Real.sqrt k)))
  rw [four]
  dsimp only [geEndpointBill,FrequencyEnvelope.rate,FrequencyPower.factor]
  simp only [one_div,div_eq_mul_inv] at *
  linarith only [af,bf]

#print axioms lcmFourGrid
#print axioms lcmEndpointRate
end
end LegendreP2.Proofs.H28
