import S9High.AbelGram
import S9High.Side6000To16000
import S9High.Side16000To90000
import LegendreP2.Proofs.G03.FiniteRecip
import PrimePrefix

namespace LegendreP2.Proofs.S9AbelGram
open LegendreP2.Interval LegendreP2.Proofs.G25

private theorem upper (x s c : ℝ) (tier : s=7 ∧ c=5/2 ∨ s=11 ∧ c=1)
    (hx : Real.exp s ≤ x) (stop : x < (VerifiedPrefix.cutoff:ℝ)) :
    LegendreInputs.Hleft x - LegendreInputs.center x ≤ c/(Real.log x)^3 := by
  by_cases small : x ≤ 2278383
  · exact (abs_le.mp (G03.finiteRecip x s c tier hx small)).2
  have bound := (abs_le.mp (VerifiedPrefix.checked x (le_of_not_ge small) stop)).2
  have hp : LegendreInputs.Hleft x ≤ LegendreInputs.primeH x := by
    rw [G03.Hleft_eq,G03.primeH_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p h
    have xp : 0 ≤ x := by linarith
    obtain ⟨h1,h2⟩ := (Primes.mem_primesLT_real xp).mp h
    exact (Primes.mem_primesLE_real xp).mpr ⟨h1.le,h2⟩
  have lc := Real.log_pos (show 1 < x by linarith)
  have cost : (1/5:ℝ) ≤ c := by rcases tier with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  exact (sub_le_sub_right hp _).trans (bound.trans (div_le_div_of_nonneg_right cost (by positivity)))

def level (a : ℚ) : ℚ := if 11 ≤ a then 1 else 5/2
def anchorOK (a : ℚ) : Bool :=
  decide (8 ≤ a ∧ a ≤ 12 ∧ 6000 ≤ (expPoint 16 a).lo ∧ (expPoint 16 a).hi ≤ 90000)
def fee (a : ℚ) : ℚ := if anchorOK a then level a/a^3 else 2*(level a/a^3)

private theorem drift (a b : ℚ) (minimum : 7 ≤ a) (upto : (expPoint 16 b).hi < (VerifiedPrefix.cutoff:ℚ))
    (anchor : (expPoint 16 a).hi ≤ 2278383) (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) b) :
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
  have stop := ((Real.exp_le_exp.mpr ht.2).trans (expPoint_sound 16 b).2).trans_lt
    ((Rat.cast_lt (K:=ℝ)).mpr upto)
  have hi := upper (Real.exp t) s (level a) tiers (Real.exp_le_exp.mpr (sm.trans ht.1))
      (by exact_mod_cast stop)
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
  · have lo := (abs_le.mp (G03.finiteRecip (Real.exp a) s (level a) tiers
        (Real.exp_le_exp.mpr sm) ((expPoint_sound 16 a).2.trans (by exact_mod_cast anchor)))).1
    simp only [LegendreInputs.center,Real.log_exp] at lo
    rw [fee,ite_eq_right pos]
    push_cast
    linarith only [lo,hi,hi']

def loss (C : ℕ) (a b : ℚ) : ℚ := (C:ℚ)/(C-1)*
  ((b+37/25)*knotLogUpper a b-(b-a)+(b-a+37/25)*fee a)

theorem certified (R C : ℕ) (a b full : ℚ) (cp : 1<C) (cr : C≤R)
    (minimum : 7≤a) (ab : a≤b) (left : (expPoint 16 a).hi ≤ (C:ℚ))
    (anchor : (expPoint 16 a).hi ≤ 2278383) (upto : (expPoint 16 b).hi < (VerifiedPrefix.cutoff:ℚ))
    (right : Real.log (R:ℝ) ≤ (b:ℝ)) (base : (full:ℝ) ≤ Skeleton.gram (Skeleton.gramSupport (R:ℝ) R)) :
    ((full-loss C a b:ℚ):ℝ) ≤ Skeleton.gram (Skeleton.gramSupport (R:ℝ) C) := by
  have ap : 0<a := by linarith
  have bp : 0<b := ap.trans_le ab
  have ar := (Rat.cast_pos (K:=ℝ)).mpr ap
  have br := (Rat.cast_pos (K:=ℝ)).mpr bp
  have rp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have lhs := (expPoint_sound 16 a).2.trans ((Rat.cast_le (K:=ℝ)).mpr left)
  have h := paid ar ((Rat.cast_le (K:=ℝ)).mpr ab) cp cr (by exact_mod_cast lhs)
    ((Real.log_le_iff_le_exp rp).mp right) base (drift a b minimum upto anchor)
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

#print axioms certified
end LegendreP2.Proofs.S9AbelGram
