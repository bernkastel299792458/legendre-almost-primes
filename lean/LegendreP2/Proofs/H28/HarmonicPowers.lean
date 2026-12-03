import LegendreP2.Proofs.H28.WheelHarmonic

/-! S7 JOINT_PROOF §V. Transfer the sharp coprime harmonic prefix
bound to each power of the remaining logarithmic range. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def harmonicPower (N k : ℕ) (y : ℝ) : ℝ :=
  ∑ a ∈ Ioc 0 N, if a.Coprime 210 then (y-Real.log a)^k/a else 0

private theorem incrementPower (k : ℕ) {a b : ℝ} (ap : 0 ≤ a) (ab : a ≤ b) :
    (k+1:ℝ)*(b-a)*a^k ≤ b^(k+1)-a^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih ap
    have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap ab (k+1)) (sub_nonneg.mpr ab)
    push_cast
    simp only [pow_succ] at *
    nlinarith only [h,g]

private def remaining (n : ℕ) (y : ℝ) := y-(coprimeHarmonic n-1)/(8/35)

private theorem harmonicReserve (n k : ℕ) (y : ℝ) (np : 0 < n) (Y : Real.log n ≤ y) :
    harmonicPower n k y + (8/35)/(k+1:ℝ)*(remaining n y)^(k+1) ≤
      y^k+(8/35)/(k+1:ℝ)*y^(k+1) := by
  induction n,np using Nat.le_induction with
  | base => simp [harmonicPower,coprimeHarmonic,remaining,Nat.Ioc_succ_singleton]
  | succ n np ih =>
    have n0 : (0:ℝ)<n := by exact_mod_cast np
    have next : (0:ℝ)<n+1 := by positivity
    have kp : (0:ℝ)<k+1 := by positivity
    have ln := Real.log_le_log n0 (by linarith : (n:ℝ) ≤ n+1)
    push_cast at Y
    specialize ih (ln.trans Y)
    have c (m : ℕ) (mp : 0 < m) : y-Real.log m ≤ remaining m y := by
      unfold remaining
      linarith only [coprimeHarmonic_le m mp]
    have Z : y-Real.log (n+1:ℝ) ≤ remaining (n+1) y := by simpa using c (n+1) (by omega)
    have base0 : 0 ≤ y-Real.log (n+1:ℝ) := sub_nonneg.mpr Y
    by_cases cop : (n+1).Coprime 210
    · have step : coprimeHarmonic (n+1) = coprimeHarmonic n + 1/(n+1) := by
        simp only [coprimeHarmonic,sum_Ioc_succ_top (Nat.zero_le n),if_pos cop,Nat.cast_add_one]
      have difference : remaining n y-remaining (n+1) y = (35/8)/(n+1) := by
        unfold remaining; rw [step]; ring
      have inc : remaining (n+1) y ≤ remaining n y := by
        have h : (0:ℝ) ≤ (35/8)/(n+1) := by positivity
        linarith
      have bound := incrementPower k (base0.trans Z) inc
      rw [difference] at bound
      have cmp := (div_le_div_of_nonneg_right (pow_le_pow_left₀ base0 Z k) next.le)
      have afford : (remaining (n+1) y)^k/(n+1) ≤
          (8/35)/(k+1:ℝ)*((remaining n y)^(k+1)-(remaining (n+1) y)^(k+1)) := by
        field_simp at bound ⊢
        nlinarith
      change (∑ a ∈ Ioc 0 (n+1), _) + _ ≤ _
      rw [sum_Ioc_succ_top (Nat.zero_le n),if_pos cop,Nat.cast_add_one]
      change harmonicPower n k y + _ + _ ≤ _
      linarith only [ih,cmp,afford]
    · have same : remaining (n+1) y = remaining n y := by
        simp only [remaining,coprimeHarmonic,sum_Ioc_succ_top (Nat.zero_le n),if_neg cop,add_zero]
      simpa only [harmonicPower,sum_Ioc_succ_top (Nat.zero_le n),if_neg cop,add_zero,same] using ih

theorem harmonicPower_le (N k : ℕ) (y : ℝ) (yp : 0 ≤ y) (bound : (N:ℝ) ≤ Real.exp y) :
    harmonicPower N k y ≤ y^k+(8/35)/(k+1:ℝ)*y^(k+1) := by
  by_cases zero : N=0
  · subst N; simp [harmonicPower]; positivity
  have pos := Nat.pos_of_ne_zero zero
  have logN := (Real.log_le_iff_le_exp (by exact_mod_cast pos)).mpr bound
  have pay := harmonicReserve N k y pos logN
  have z : 0 ≤ remaining N y := by
    unfold remaining; linarith only [coprimeHarmonic_le N pos,logN]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg z _))).trans pay

#print axioms harmonicPower_le
end
end LegendreP2.Proofs.H28
