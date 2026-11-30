import LegendreP2.Proofs.H27b.TailSum
import LegendreP2.Proofs.H27b.TailReal
import LegendreP2.Proofs.H27b.TailTariffs
import LegendreP2.Proofs.H27b.RootChecker

/-! S5 ASSEMBLY §4. The numerical ray envelope pays the true positive
Fourier shell price for every subset of a tail-row prime band. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

def cells (m : Bool) := if m then (s5Grid 8).marked else (s5Grid 8).deduct

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem domains (m : Bool) : (cells m).all (fun c => inputsOK c &&
    decide (tau*c.hi ≤ 1/2 ∧ 0 ≤ amplitude m c)) = true := by cases m <;> decide +kernel

theorem cell_budget_of_charge (pe : LegendreInputs.PrimeEstimates) (m : Bool) (c : S5Cell)
    (hmem : c ∈ cells m) (n : ℕ) (hn : 1 ≤ n) (hc : (s5Row 8).Contains (logX n))
    (pr : charge m c (logX n) ≤ (fee m c:ℝ))
    (P : Finset ℕ) (hP : P ⊆ axisPrimes ((s5Row 8).cut n c.lo) ((s5Row 8).cut n c.hi)) :
    (amplitude m c:ℝ) * bandShellPrice P
      ((10331/100000)*Real.exp ((rootLevel (s5Row 8) c:ℝ)*logX n)) ((s5Row 8).cut n c.hi)
      n (rootFrequency n c) ≤ (s5Row 8).unitMass n*(fee m c:ℝ) := by
  obtain ⟨valid,cond⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (domains m) c hmem)
  obtain ⟨tbound,apos⟩ := of_decide_eq_true cond
  unfold inputsOK at valid
  split at valid
  next κ eq =>
    obtain ⟨hk,hlo,_,hlt,_⟩ := of_decide_eq_true valid
    let t₀ := tau*c.lo
    let t₁ := tau*c.hi
    let σ := c.level - t₁
    let L := logX n
    let A := (amplitude m c : ℝ)
    have hL : 950 ≤ L := by simpa only [show (s5Row 8).lo=950 from rfl,Rat.cast_ofNat] using hc.1
    have hta : 0 ≤ tau := by norm_num [tau]
    have ht₀₁ : (t₀:ℝ) ≤ t₁ := by exact_mod_cast mul_le_mul_of_nonneg_left hlt.le hta
    have ht₀q : 24 ≤ 950*t₀ := by simpa only [t₀,mul_assoc] using hlo
    have ht₀ : 24 ≤ 950*(t₀:ℝ) := by exact_mod_cast ht₀q
    have ht₁q : t₁ ≤ (1/2:ℚ) := tbound
    have ht₁ : (t₁:ℝ) ≤ 1/2 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using Rat.cast_le (K:=ℝ) |>.mpr ht₁q
    have hκ : 65 ≤ 950*(κ:ℝ) := by exact_mod_cast hk
    have cut (v : ℚ) : (s5Row 8).cut n v = Real.exp (((tau*v:ℚ):ℝ)*L) := rootCut_exp _ _ _
    have actual := shells_sum pe n hn t₀ t₁ σ κ hL ht₀ ht₀₁ ht₁ hκ P (fun p hp => by
      obtain ⟨pr,lo,hi⟩ := axis_mem.mp (hP hp)
      rw [cut] at lo hi
      exact ⟨pr,lo,hi.le⟩)
    rw [charge_eq c κ eq m L] at pr
    change (tau:ℝ)*A*L/2*normalizedShells t₀ t₁ σ κ (density t₀) L ≤ _ at pr
    have dd : (density t₀:ℝ) = 1/(2*(950*(t₀:ℝ)-7/10))+(42/100)/(950*(t₀:ℝ)-7/10)^3 := by
      unfold density; push_cast; ring
    dsimp only at actual
    rw [← dd] at actual
    have mass : (s5Row 8).unitMass n = 2*n/((tau:ℝ)*L) := by
      simp [BandRow.unitMass,show (s5Row 8).delta = 0 from rfl,show (s5Row 8).tau=tau from rfl,L]
    rw [mass,cut,rootFrequency,eq]
    change A*bandShellPrice P _ _ _ _ ≤ _
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ (show 0 < (tau:ℝ)*L by
      have : 0 < L := by linarith
      exact mul_pos (by norm_num [tau]) this)]
    have weighted := mul_le_mul_of_nonneg_left actual (Rat.cast_nonneg.mpr apos)
    have hweight := mul_le_mul_of_nonneg_right weighted
      (mul_nonneg (Rat.cast_nonneg.mpr hta) (show 0 ≤ L by linarith))
    have cap := mul_le_mul_of_nonneg_left pr (show 0 ≤ 2*(n:ℝ) by positivity)
    change (A*bandShellPrice P ((10331/100000)*Real.exp ((σ:ℝ)*L))
        (Real.exp ((t₁:ℝ)*L)) n (2*(⌊Real.exp ((κ:ℝ)*L)/2⌋₊+1)))*((tau:ℝ)*L) ≤ _
    linear_combination hweight + cap
  all_goals contradiction

end LegendreP2.Proofs.H27b.Tail
