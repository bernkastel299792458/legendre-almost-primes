import LegendreP2.Proofs.H27b.TailShapes
import LegendreP2.Proofs.G27.ShellBand
import LegendreP2.Proofs.G27.SlabScaling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! S5 ASSEMBLY §4. Use an even cutoff and retain the harmonic gain at
K/2 from the exact reflected Vaaler weights, uniformly for L ≥ 950. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem frequency_bounds {L κ : ℝ} (hL : 950 ≤ L) (hκ : 65 ≤ 950*κ) :
    let m := ⌊Real.exp (κ*L)/2⌋₊+1
    let K := 2*m
    slabFlatCap m ≤ flat κ L ∧
      slabPoisson L K ≤ 9+(1+κ)*L ∧ Real.exp (κ*L) ≤ K+1 ∧
      (K:ℝ) ≤ 2*Real.exp (κ*L) := by
  let x := κ*L
  let m := ⌊Real.exp x/2⌋₊+1
  let K := 2*m
  have hk₀ : 0 ≤ κ := by linarith
  have hx : 65 ≤ x := by dsimp [x]; nlinarith only [hκ,mul_le_mul_of_nonneg_left hL hk₀]
  have e5 : 100 ≤ Real.exp 5 := by
    have he : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) he 5
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have hx100 := e5.trans (Real.exp_le_exp.mpr (show 5 ≤ x by linarith))
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hmf : (m:ℝ) ≤ Real.exp x/2+1 := by
    dsimp [m]; push_cast; linarith [Nat.floor_le (show 0 ≤ Real.exp x/2 by positivity)]
  have hmL : Real.exp x/2 < (m:ℝ) := by
    simpa only [m,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (Real.exp x/2)
  have hmU : (m:ℝ) ≤ (51/100)*Real.exp x := by linarith
  have hlog := Real.log_le_log hm' hmU
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hlog' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 51/100)
  have hw : (1+Real.log m)/Real.pi ≤ (51/100+x)/(314/100) := by
    have hp : (314/100:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
    apply (div_le_div_of_nonneg_right (by linarith only [hlog,hlog'] : 1+Real.log m ≤ 51/100+x)
      Real.pi_pos.le).trans
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hp
  have hfr : (m:ℝ)/(2*m+1) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have kcap : (K:ℝ) ≤ 2*Real.exp x := by dsimp [K]; push_cast; linarith
  have hnum : (34:ℝ)*K ≤ Real.exp 5*Real.exp x := by
    nlinarith only [kcap,mul_le_mul_of_nonneg_right e5 (Real.exp_pos x).le, (Real.exp_pos x).le]
  have hlogK := Real.log_le_log (show (0:ℝ) < 34*K by dsimp [K]; positivity) hnum
  rw [← Real.exp_add, Real.log_exp] at hlogK
  have hp3 : 3/Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.pi_gt_three.le
  refine ⟨?_, ?_, ?_, kcap⟩
  · change (1+Real.log m)/Real.pi+(m:ℝ)/(2*m+1) ≤ (51/100)/(314/100)+1/2+(κ/(314/100))*L
    dsimp [x] at hw
    linarith only [hw,hfr]
  · change 4+3/Real.pi*(L+Real.log (34*K)) ≤ _
    have hh : L+Real.log (34*K) ≤ L+5+x := by linarith
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 3/Real.pi by positivity)
    have g := mul_le_mul_of_nonneg_right hp3 (show 0 ≤ L+5+x by linarith)
    dsimp [x] at h g; linarith only [h,g]
  · change Real.exp x ≤ (K:ℝ)+1
    dsimp [K]; push_cast; linarith

end LegendreP2.Proofs.H27b.Tail
