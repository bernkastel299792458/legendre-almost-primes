import Block16Flat
import LegendreP2.Proofs.H28.FreqGeometry
import LegendreP2.Proofs.H28.FreqRayMoments

namespace ClosedCusp.SmallBoxes
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 Finset Real Filter
open scoped BigOperators
noncomputable section

private theorem shift (f : ℕ → ℝ) (N : ℕ) :
    (∑ k∈range N, f (k+1)) = ∑ k∈Icc 1 N, f k := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,sum_Icc_succ_top (by omega),ih]

theorem high_sum (b : FourierBox) (l s t : ℝ) (hs : 0<s) (ht : t<1)
    (sm : Summable (fun k : ℕ => ((k:ℝ)+1)^t*smoothPrice b (k+1) l s)) :
    (∑' k : ℕ, ((k:ℝ)+1)^t*smoothPrice b (k+1) l s) ≤ 
    (highFrequency b s/Real.pi)*(1+1/(1-t)) := by
  let B := highFrequency b s
  have bp : 0 ≤ B := div_nonneg (mul_nonneg (b.hu.trans_le b.u_order).le (b.hv.trans_le b.v_order).le)
    (mul_pos Real.pi_pos hs).le
  have major (k : ℕ) : ((k:ℝ)+1)^t*smoothPrice b (k+1) l s ≤ 
      (B/Real.pi)*((k:ℝ)+1)^(t-2) := by
    let x := (k:ℝ)+1
    have xp : 0<x := by dsimp [x];positivity
    have point : Flat.price (lowFrequency b l) B k ≤ B/x/x :=
      div_le_div_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) xp.le
    rw [Block16.project_flat]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left point (inv_nonneg.mpr Real.pi_pos.le))
      (Real.rpow_nonneg xp.le t)).trans_eq
    change x^t*(Real.pi⁻¹*(B/x/x)) = B/Real.pi*x^(t-2)
    rw [Real.rpow_sub xp]
    norm_num
    ring
  apply le_of_tendsto_of_tendsto' sm.hasSum.tendsto_sum_nat tendsto_const_nhds
  intro N
  apply (sum_le_sum (s:=range N) (fun i _ => major i)).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg bp Real.pi_pos.le)
  rw [show (∑ i∈range N, ((i:ℝ)+1)^(t-2)) = ∑ i∈Icc 1 N,(i:ℝ)^(t-2) by
    simpa only [Nat.cast_add,Nat.cast_one] using shift (fun i => (i:ℝ)^(t-2)) N]
  cases N with
  | zero => simp;positivity
  | succ N =>
    have ps := boundedPowerSum (N+1) (by omega) (t-2) (by linarith) (by linarith)
    have nonneg := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (N+1)) ((t-2)+1)
    apply ps.trans
    rw [show t-2+1= -(1-t) by ring,div_neg]
    apply add_le_add_right
    rw [←neg_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (N+1)) (-(1-t))]

theorem interpolate (m A B S u v t : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ A) (hb : 0 ≤ B) (sp : 0<S)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (left : m ≤ A*S^(-u)) (right : m ≤ B*S^(-v)) :
    m ≤ (A^(1-t)*B^t)*S^(-(u*(1-t)+v*t)) := by
  by_cases mz : m=0
  · rw [mz];positivity
  have mp := lt_of_le_of_ne hm (Ne.symm mz)
  have eq : m=m^(1-t)*m^t := by rw [←Real.rpow_add mp,sub_add_cancel,Real.rpow_one]
  apply eq.le.trans
  apply (mul_le_mul (Real.rpow_le_rpow hm left (by linarith)) (Real.rpow_le_rpow hm right ht0)
    (Real.rpow_nonneg hm t) (Real.rpow_nonneg (mul_nonneg ha (Real.rpow_nonneg sp.le _)) _)).trans_eq
  rw [Real.mul_rpow ha (Real.rpow_nonneg sp.le _),Real.mul_rpow hb (Real.rpow_nonneg sp.le _),
    ←Real.rpow_mul sp.le,←Real.rpow_mul sp.le]
  rw [show -(u*(1-t)+v*t) = -u*(1-t)+ -v*t by ring,Real.rpow_add sp];ring

def scale (g i j : ℕ) : ℝ := (g:ℝ)*(2:ℝ)^i*2^j
def decay (s : ℝ) (i : ℕ) := dyadicRatio s^i

theorem split_scale (g i j : ℕ) (p : ℝ) :
    scale g i j^(-p) = (g:ℝ)^(-p)*decay p i*decay p j := by
  unfold scale decay dyadicRatio
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_comm (i:ℝ),mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num)]

#print axioms high_sum
#print axioms interpolate
#print axioms split_scale
end
end ClosedCusp.SmallBoxes
