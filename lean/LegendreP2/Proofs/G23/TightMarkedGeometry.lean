import LegendreP2.Proofs.G23.TightMarkedData

/-! S9 §4. Every selected true prime lies inside the moving half-open band.
Lower the weight on the true prime before applying its quotient sieve. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton LegendreP2.Interval
noncomputable section

private theorem mark_exp_upper (i : Fin 16) (n : ℕ) (hu : logX n ≤ (cellHi i : ℝ))
    (t : ℚ) (ht : 0 ≤ t) (v : ℕ)
    (h : (expPoint 10 (t*(259/500)*cellHi i)).hi ≤ v) :
    Real.exp ((t:ℝ)*(259/500)*logX n) ≤ v := by
  have he := (expPoint_sound 10 (t*(259/500)*cellHi i)).2
  push_cast at he
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by positivity))).trans
  exact he.trans (by exact_mod_cast h)

private theorem row19_exp_z (n : ℕ) :
    (row19.band.kernel n).z = Real.exp ((178/1000)*(259/500)*logX n) := by
  change Real.exp (((259/500 : ℚ) : ℝ) * _) ^ (((89/500 : ℚ) : ℝ)) = _
  rw [← Real.exp_mul]
  congr 1
  push_cast
  ring

theorem mark_band_weight (i : Fin 16) (n : ℕ)
    (hl : (cellLo i : ℝ) ≤ logX n) (hu : logX n ≤ (cellHi i : ℝ))
    (p : ℕ) (hp : p ∈ markPrimes i) :
    p.Prime ∧ (row19.band.kernel n).z ≤ (p:ℝ) ∧ (p:ℝ) < (row19.band.kernel n).Z ∧
      0 ≤ (markWeight i p : ℝ) ∧ (markWeight i p : ℝ) ≤ (row19.band.kernel n).w p := by
  have hmem := Finset.mem_filter.mp hp
  obtain ⟨hr,hpr⟩ := Finset.mem_filter.mp hmem.1
  have hcut := mark_cuts i
  have eA := mark_exp_upper i n hu _ (by norm_num) _ hcut.1
  have eB := mark_exp_upper i n hu _ (by norm_num) _ hcut.2.1
  have eC := mark_exp_upper i n hu _ (by norm_num) _ hcut.2.2.1
  have hpa : (markCutA i : ℝ) ≤ p := by exact_mod_cast hmem.2
  have hpd : p ≤ markCutD i-1 := by
    have := Finset.mem_range.mp hr
    omega
  have hpZ : (p:ℝ) < (row19.band.kernel n).Z := by
    rw [row19_exp_Z]
    have he := (expPoint_sound 10 (253/1000*(259/500)*cellLo i)).1
    push_cast at he
    have hlower : ((markCutD i-1:ℕ):ℝ) <
        ((expPoint 10 (253/1000*(259/500)*cellLo i)).lo:ℝ) := by exact_mod_cast hcut.2.2.2
    have hlower' := ((Nat.cast_le.mpr hpd : (p:ℝ) ≤ _).trans_lt hlower).trans_le he
    apply hlower'.trans_le
    apply Real.exp_le_exp.mpr
    linarith
  have hph : (cellLo i : ℝ) > 0 := by
    have : ∀ j : Fin 16, (0:ℚ) < cellLo j := by decide +kernel
    exact_mod_cast this i
  have hL : 0 < (259/500:ℝ)*logX n := by linarith
  have ht (t : ℚ) (he : Real.exp ((t:ℝ)*(259/500)*logX n) ≤ p) :
      (t:ℝ) ≤ Real.log p / Real.log (row19.band.kernel n).D := by
    rw [row19_exp_D, Real.log_exp, le_div_iff₀ hL, ← mul_assoc]
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hpr.pos)).2 he
  have weightLower (t w : ℚ) (ht' : (t:ℝ) ≤ Real.log p / Real.log (row19.band.kernel n).D)
      (ht0 : 0 ≤ t)
      (hw : w ≤ row19.band.U - row19.band.V ∧ w ≤ t-row19.band.V ∧
          w ≤ row19.band.curve * 9 * (row19.band.U-1/3)*t^2) :
      (w:ℝ) ≤ (row19.band.kernel n).w p := by
    set x := Real.log p / Real.log (row19.band.kernel n).D
    have ht0' : (0:ℝ) ≤ t := by exact_mod_cast ht0
    have hpow : (t:ℝ)^2 ≤ x^2 := pow_le_pow_left₀ ht0' ht' 2
    change (w:ℝ) ≤ min ((row19.band.U:ℝ)-(row19.band.V:ℝ))
      (min (x-(row19.band.V:ℝ))
        ((row19.band.curve:ℝ)*9*((row19.band.U:ℝ)-1/3)*x^2))
    refine le_min (by exact_mod_cast hw.1) (le_min ?_ ?_)
    · exact (show (w:ℝ) ≤ (t:ℝ)-(row19.band.V:ℝ) by exact_mod_cast hw.2.1).trans
        (sub_le_sub_right ht' _)
    · have hcoef : 0 ≤ row19.band.curve*9*(row19.band.U-1/3) := by decide +kernel
      have hcoef' := (Rat.cast_nonneg (K := ℝ)).mpr hcoef
      have hprice := (Rat.cast_le (K := ℝ)).mpr hw.2.2
      push_cast at hcoef' hprice
      exact hprice.trans (mul_le_mul_of_nonneg_left hpow hcoef')
  refine ⟨hpr, ?_, hpZ, ?_, ?_⟩
  · rw [row19_exp_z]
    push_cast at eA
    exact eA.trans hpa
  · unfold markWeight
    split_ifs <;> exact Rat.cast_nonneg.mpr (by decide +kernel)
  · unfold markWeight
    split_ifs with hC hB
    · exact weightLower _ _ (ht _ (eC.trans (by exact_mod_cast hC))) (by decide +kernel) (by decide +kernel)
    · exact weightLower _ _ (ht _ (eB.trans (by exact_mod_cast hB))) (by decide +kernel) (by decide +kernel)
    · exact weightLower _ _ (ht _ (eA.trans hpa)) (by decide +kernel) (by decide +kernel)

end
end LegendreP2.Proofs.G23
