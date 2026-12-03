import FlatTariff
import Block16Spatial

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

theorem project_flat (b : FourierBox) (l s : ℝ) (k : ℕ) : smoothPrice b (k+1) l s =
    Real.pi⁻¹*Flat.price (lowFrequency b l) (highFrequency b s) k := by
  unfold smoothPrice Flat.price lowFrequency highFrequency
  push_cast
  have a : Real.pi*((k:ℝ)+1)*l/(b.u₀*b.v₀) = Real.pi*l/(b.u₀*b.v₀)*((k:ℝ)+1) := by ring
  have d : b.u₁*b.v₁/(Real.pi*((k:ℝ)+1)*s) = b.u₁*b.v₁/(Real.pi*s)/((k:ℝ)+1) := by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [a,d]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem rho_upper (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    T n * radius n^2/(Real.pi*smooth n) ≤ 15204/1000 := by
  rw [rho_eq n hn]
  have U : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  calc _ ≤ Real.exp ((3/200)*228)/(2*Real.pi*(8/25)) := by
             apply div_le_div_of_nonneg_right _ (by positivity)
             exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left U (by norm_num))
       _ ≤ _ := by apply le_of_lt; interval_cert 32 22

def ordinary (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) (k : ℕ) :=
  smoothPrice (box n g e i j hg he) (k+1) (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ))

theorem flat_and_decaying (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) :
    let P := ordinary n g e i j hg he
    (Summable P ∧ (∑' k, P k) ≤ 1261/1000) ∧
    (Summable (fun k : ℕ => ((k:ℝ)+1)^(-(1/2):ℝ)*P k) ∧
      (∑' k : ℕ, ((k:ℝ)+1)^(-(1/2):ℝ)*P k) ≤ 1261/1000) := by
  let b := box n g e i j hg he
  let c := (g*e^2:ℝ)
  let l := len n / c
  let s := smooth n / c
  let P := ordinary n g e i j hg he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have gc : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hc : 0 < c := by dsimp [c]; positivity
  have hh : 0 < smooth n := by unfold smooth; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hl : 0 < l := by dsimp [l,len]; positivity
  have low : 0 ≤ lowFrequency b l := div_nonneg (mul_nonneg Real.pi_pos.le hl.le) (mul_pos b.hu b.hv).le
  have high : 0 < highFrequency b s := div_pos
    (mul_pos (b.hu.trans_le b.u_order) (b.hv.trans_le b.v_order)) (mul_pos Real.pi_pos hs)
  have ab : lowFrequency b l * highFrequency b s ≤ 17/2 := by
    have hu : b.u₁ ≤ 2*b.u₀ := by dsimp [b,box,geBox]; linarith
    have hv : b.v₁ ≤ 2*b.v₀ := by dsimp [b,box,geBox]; linarith
    have prod : b.u₁*b.v₁ ≤ 4*(b.u₀*b.v₀) := by
      have := mul_le_mul hu hv ((b.hv.trans_le b.v_order).le) (by linarith [b.hu]); linarith
    have ratio : 4*l/s = 17/2 := by dsimp [l,s,len,smooth]; field_simp; ring
    rw [← ratio]
    unfold lowFrequency highFrequency
    have hπ := Real.pi_pos
    have bu := b.hu
    have bv := b.hv
    field_simp
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr prod)]
  have scale : highFrequency b s = (T n*radius n^2/(Real.pi*smooth n))/g/(2:ℝ)^i/(2:ℝ)^j := by
    change (oddBoxTop (T n*radius n/(g*e:ℝ)) i * oddBoxTop (radius n/(g*e:ℝ)) j)/(Real.pi*(smooth n/(g*e^2:ℝ))) = _
    unfold oddBoxTop
    field_simp
  have h0 : 0 ≤ T n*radius n^2/(Real.pi*smooth n) := by have := T_pos n; positivity
  have clip : highFrequency b s ≤ 15204/1000 := by
    rw [scale]
    apply le_trans _ (rho_upper n hn onRow)
    apply (div_le_self (by positivity) (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))).trans
    apply (div_le_self (by positivity) (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))).trans
    exact div_le_self h0 gc
  have tariff := Flat.raw_cap low high ab clip
  have each (k : ℕ) : P k = Real.pi⁻¹*Flat.price (lowFrequency b l) (highFrequency b s) k := project_flat b l s k
  have sm : Summable P := by simp_rw [funext each]; exact tariff.1.mul_left _
  have total : (∑' k, P k) ≤ 1261/1000 := by
    rw [funext each,tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left tariff.2 (inv_nonneg.mpr Real.pi_pos.le)
    exact h.trans_eq (by field_simp)
  have pp (k : ℕ) : 0 ≤ P k := by rw [each]; unfold Flat.price; positivity
  have nonneg (k : ℕ) : 0 ≤ ((k:ℝ)+1)^(-(1/2):ℝ)*P k := mul_nonneg (by positivity) (pp k)
  have sub (k : ℕ) : ((k:ℝ)+1)^(-(1/2):ℝ)*P k ≤ P k := by
    exact mul_le_of_le_one_left (pp k) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num))
  have minus := Summable.of_nonneg_of_le nonneg sub sm
  exact ⟨⟨sm,total⟩,minus,(minus.tsum_le_tsum sub sm).trans total⟩

#print axioms flat_and_decaying
end
end ClosedCusp.Block16
