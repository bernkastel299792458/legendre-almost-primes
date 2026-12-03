import PrimeAlternative.LcmSource.LcmGeometry
import PrimeAlternative.LcmSource.LcmScalarData
import PrimeAlternative.H28Source.QuarterCap

/-! U2t F-SQ. Pay the four dyadic sums using rational reciprocal
quarter powers and the certified profile, with its finite support. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

private theorem finitePrimeSeries (p : ℕ) (hp : 0<p) (r : ℚ) (rp : 0≤r)
    (ok : 1 ≤ r^4*(2:ℚ)^p) (depth : ℕ) :
    primeGeom ((p:ℝ)/4) depth ≤ ((∑ i ∈ range depth, r^i : ℚ):ℝ) := by
  let z := dyadicRatio ((p:ℝ)/4)
  have zp : 0 ≤ z := Real.rpow_nonneg (by norm_num) _
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have zl : z<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2)
    (neg_lt_zero.mpr (div_pos pp (by norm_num : (0:ℝ)<4)))
  have qr := negQuarterBound 2 p r (by decide) (decide_eq_true ⟨rp,ok⟩)
  have eq : (∑ i ∈ range depth, z^i) = primeGeom ((p:ℝ)/4) depth :=
    (eq_div_iff (sub_pos.mpr zl).ne').mpr (geom_sum_mul_neg _ _)
  rw [← eq,Rat.cast_sum]
  exact sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ zp qr i

private theorem finiteModulusSeries (s : LcmShape) (D : Finset ℕ) (rangeD : D ⊆ range s.boxes.size)
    (ok : s.check) (q : ℕ) (r limit : ℚ) (rp : 0≤r) (rTop : 1 ≤ r^4*(2:ℚ)^q)
    (test : (∑ j ∈ range s.boxes.size, (s.norm j).height*r^j) ≤ limit) :
    (∑ j ∈ D, ((s.norm j).height:ℝ)*dyadicRatio ((q:ℝ)/4)^j) ≤ (limit:ℝ) := by
  have zr : dyadicRatio ((q:ℝ)/4) ≤ (r:ℝ) := by
    simpa only [dyadicRatio,Nat.cast_ofNat] using
      negQuarterBound 2 q r (by decide) (decide_eq_true ⟨rp,rTop⟩)
  have nn (j : ℕ) (hj : j ∈ range s.boxes.size) : 0 ≤ ((s.norm j).height:ℝ) := by
    exact_mod_cast (ok.2.2.2 ⟨j,mem_range.mp hj⟩).1.1
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr test)
  rw [Rat.cast_sum]
  apply (sum_le_sum_of_subset_of_nonneg rangeD (fun j hj _ => mul_nonneg (nn j hj)
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))).trans
  apply sum_le_sum; intro j hj
  simpa only [Rat.cast_mul,Rat.cast_pow] using mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) zr j) (nn j hj)

theorem lcmSeriesTerm (g : LcmGrant) (T R : ℝ) (P D : Finset ℕ) (i : Fin 4)
    (tp : 0≤T) (rp : 0≤R) (qCut : P ⊆ range g.depth) (mCut : D ⊆ range g.shape.boxes.size)
    (shape : g.shape.check) (test : g.spatialCheck i) (s0 : 0≤g.sparse i) (c0 : 0≤g.coef i) :
    (g.coef i:ℝ)*g.sparse i*
      lcmGridMonomial g.swap T R (fun j => ((g.shape.norm j).height:ℝ)) P D ((lcmP4 i:ℝ)/4) ((lcmQ4 i:ℝ)/4) ≤
      lcmMonomial g.swap T R ((lcmP4 i:ℝ)/4) ((lcmQ4 i:ℝ)/4)*((lcmScale4 i:ℝ)*(g.term i).factor) := by
  obtain ⟨q0,m0,_,qbound,mbound,msum,price⟩ := test
  let u := g.qPower i
  let v := g.mPower i
  let S := g.shape
  let M := (g.term i).modulusSum
  let Z := (∑ n ∈ range g.depth, (g.term i).primeRatio^n)
  have up : 0<u := by cases h : g.swap <;> fin_cases i <;> simp [u,LcmGrant.qPower,h,lcmP4,lcmQ4]
  have qp := finitePrimeSeries u up _ q0 qbound g.depth
  have mp := finiteModulusSeries S D mCut shape v _ M m0 mbound msum
  have h0 (j : ℕ) (hj : j ∈ D) : 0 ≤ ((S.norm j).height:ℝ) := by
    exact_mod_cast (shape.2.2.2 ⟨j,mem_range.mp (mCut hj)⟩).1.1
  have mp0 : 0≤(M:ℝ) := (sum_nonneg (fun j hj => mul_nonneg (h0 j hj)
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))).trans mp
  have upR : (0:ℝ)<(u:ℝ)/4 := div_pos (by exact_mod_cast up) (by norm_num)
  have area := lcmMonomialBound T R ((u:ℝ)/4) ((v:ℝ)/4) _ P D g.depth tp rp upR qCut h0 _ mp
  let W := T^((u:ℝ)/4)*R^((v:ℝ)/4)
  have wp : 0≤W := mul_nonneg (Real.rpow_nonneg tp _) (Real.rpow_nonneg rp _)
  have eq : lcmMonomial g.swap T R ((lcmP4 i:ℝ)/4) ((lcmQ4 i:ℝ)/4)=W := by
    cases e : g.swap <;> simp [lcmMonomial,W,u,v,LcmGrant.qPower,LcmGrant.mPower,e,mul_comm]
  have grid := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left qp wp) mp0)
  have bd := area.trans grid
  have a : lcmGridMonomial g.swap T R (fun j => ((S.norm j).height:ℝ)) P D ((lcmP4 i:ℝ)/4) ((lcmQ4 i:ℝ)/4) ≤
      W*(Z:ℝ)*M := by
    cases e : g.swap
    · simpa only [u,v,LcmGrant.qPower,LcmGrant.mPower,e,Bool.false_eq_true,if_false] using bd
    · rw [lcmMonomialSwap]
      simpa only [u,v,LcmGrant.qPower,LcmGrant.mPower,e,if_true] using bd
  have cap : (g.coef i:ℝ)*g.sparse i*((Z:ℝ)*M) ≤ (lcmScale4 i:ℝ)*(g.term i).factor := by exact_mod_cast price
  rw [eq]
  apply (mul_le_mul_of_nonneg_left a (mul_nonneg (by exact_mod_cast c0) (by exact_mod_cast s0))).trans
  exact (by ring : (g.coef i:ℝ)*g.sparse i*(W*Z*M)=W*((g.coef i:ℝ)*g.sparse i*(Z*M))).le.trans
    (mul_le_mul_of_nonneg_left cap wp)

#print axioms lcmSeriesTerm
end
end LegendreP2.Proofs.H28
