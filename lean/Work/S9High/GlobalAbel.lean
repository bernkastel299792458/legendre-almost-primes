import S9High.AbelPrefix
namespace LegendreP2.Proofs.S9AbelGram
open LegendreP2.Interval LegendreP2.Proofs.G25
private theorem globalDrift (pe : LegendreInputs.PrimeEstimates) (a b : ℚ) (minimum : 7 ≤ a)
    (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) b) :
    LegendreInputs.Hleft (Real.exp t) - LegendreInputs.Hleft (Real.exp a) ≤
      Real.log t - Real.log a + (fee a:ℝ) := by
  let s : ℝ := if 11 ≤ a then 11 else 7
  have tiers : s=7 ∧ (level a:ℝ)=5/2 ∨ s=11 ∧ (level a:ℝ)=1 := by
    by_cases h : 11 ≤ a <;> norm_num [s,level,h]
  have sm : s ≤ (a:ℝ) := by
    by_cases h : 11 ≤ a
    · simp only [s,ite_eq_left h]
      exact_mod_cast h
    · simp only [s,ite_eq_right h]
      exact_mod_cast minimum
  have a0 : 0 < (a:ℝ) := Rat.cast_pos.mpr (by linarith)
  have c0 : 0 ≤ (level a:ℝ) := by rcases tiers with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> norm_num
  have bound (y : ℝ) (hy : s ≤ y) : |LegendreInputs.Hleft (Real.exp y)-LegendreInputs.center (Real.exp y)| ≤ (level a:ℝ)/y^3 := by
    rcases tiers with ⟨q,e⟩ | ⟨q,e⟩
    · rw [q] at hy
      simpa only [e,Real.log_exp] using pe.h7 _ (Real.exp_le_exp.mpr hy)
    · rw [q] at hy
      simpa only [e,Real.log_exp] using pe.h11 _ (Real.exp_le_exp.mpr hy)
  have hi := (abs_le.mp (bound t (sm.trans ht.1))).2
  have hi' : (level a:ℝ)/t^3 ≤ (level a:ℝ)/(a:ℝ)^3 :=
    div_le_div_of_nonneg_left c0 (by positivity) (by gcongr; exact ht.1)
  simp only [LegendreInputs.center,Real.log_exp] at hi
  by_cases pos : anchorOK a = true
  · obtain ⟨_,_,lo,up⟩ := of_decide_eq_true (show decide _ = true from pos)
    have lo' : 6000 ≤ Real.exp (a:ℝ) := (by exact_mod_cast lo : (6000:ℝ) ≤ ((expPoint 16 a).lo:ℝ)) |>.trans (expPoint_sound 16 a).1
    have up' : Real.exp (a:ℝ) ≤ 90000 := (expPoint_sound 16 a).2.trans (by exact_mod_cast up)
    have non : 0 ≤ LegendreInputs.Hleft (Real.exp a)-Real.log (Real.log (Real.exp a))-LegendreInputs.mertensConstant := by
      by_cases mid : Real.exp (a:ℝ) ≤ 16000
      · linarith only [(_root_.S9Signed.Side6000To16000.error_bound _ lo' mid).1]
      · linarith only [(_root_.S9Signed.Side16000To90000.error_bound _ (le_of_not_ge mid) up').1]
    simp only [Real.log_exp] at non
    rw [fee,ite_eq_left pos]
    push_cast
    linarith only [non,hi,hi']
  · have lo := (abs_le.mp (bound a sm)).1
    simp only [LegendreInputs.center,Real.log_exp] at lo
    rw [fee,ite_eq_right pos]
    push_cast
    linarith only [lo,hi,hi']

theorem globalCertifiedLog (pe : LegendreInputs.PrimeEstimates) (R C : ℕ) (a b full : ℚ) (cp : 1<C) (cr : C≤R)
    (minimum : 7≤a) (ab : a≤b) (left : (a:ℝ) ≤ Real.log C)
    (right : Real.log (R:ℝ) ≤ (b:ℝ)) (base : (full:ℝ) ≤ Skeleton.gram (Skeleton.gramSupport (R:ℝ) R)) :
    ((full-loss C a b:ℚ):ℝ) ≤ Skeleton.gram (Skeleton.gramSupport (R:ℝ) C) := by
  have ap : 0<a := by linarith
  have bp : 0<b := ap.trans_le ab
  have ar := (Rat.cast_pos (K:=ℝ)).mpr ap
  have br := (Rat.cast_pos (K:=ℝ)).mpr bp
  have rp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have lhs := (Real.le_log_iff_exp_le (show 0<(C:ℝ) by exact_mod_cast (show 0<C by omega))).mp left
  have h := paid ar ((Rat.cast_le (K:=ℝ)).mpr ab) cp cr (by exact_mod_cast lhs)
    ((Real.log_le_iff_le_exp rp).mp right) base (globalDrift pe a b minimum)
  have ratio := knotLogUpper_sound a b ap ab
  rw [Real.log_div br.ne' ar.ne'] at ratio
  have scale : 0 ≤ (C:ℝ)/((C:ℝ)-1) := by
    have hc : (1:ℝ)<C := by exact_mod_cast cp
    exact div_nonneg (by positivity) (by linarith)
  apply le_trans _ h
  unfold loss
  push_cast
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ scale
  have add : 0 ≤ (b:ℝ)+1.48 := by positivity
  have m := mul_le_mul_of_nonneg_left ratio add
  linarith only [m]

theorem globalCertified (pe : LegendreInputs.PrimeEstimates) (R C : ℕ) (a b full : ℚ) (cp : 1<C) (cr : C≤R)
    (minimum : 7≤a) (ab : a≤b) (left : (expPoint 16 a).hi ≤ (C:ℚ))
    (right : Real.log (R:ℝ) ≤ (b:ℝ)) (base : (full:ℝ) ≤ Skeleton.gram (Skeleton.gramSupport (R:ℝ) R)) :
    ((full-loss C a b:ℚ):ℝ) ≤ Skeleton.gram (Skeleton.gramSupport (R:ℝ) C) := by
  apply globalCertifiedLog pe R C a b full cp cr minimum ab _ right base
  have h := (expPoint_sound 16 a).2.trans ((Rat.cast_le (K:=ℝ)).mpr left)
  push_cast at h
  simpa using Real.log_le_log (Real.exp_pos _) h

#print axioms globalCertifiedLog
#print axioms globalCertified
end LegendreP2.Proofs.S9AbelGram
