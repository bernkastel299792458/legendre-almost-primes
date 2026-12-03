import S9High.FastLog
import S9High.CofactorChart

namespace ClosedCusp.FastCofactor
open LegendreP2.Interval LegendreP2.Proofs
open private nearLog nearLog_sound from LegendreP2.Interval.Log
set_option maxHeartbeats 0

/-- Compare an exponential to a rational quotient using two certified integer logarithms. -/
def fits (R D B : ℕ) (x : ℚ) : Bool :=
  decide (0 < R ∧ 0 < D*B ∧ x ≤ (S8FastLog.box R).lo-(S8FastLog.box (D*B)).hi) ||
  decide ((D:ℚ)*(expPoint 16 x).hi*B ≤ R)

theorem fits_sound {R D B : ℕ} {x : ℚ} (ok : fits R D B x=true) :
    (D:ℝ)*Real.exp x*B ≤ R := by
  simp only [fits,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨rp,db,small⟩ | exactBound
  · have a := (S8FastLog.sound R rp).1
    have b := (S8FastLog.sound (D*B) db).2
    have v := (Rat.cast_le (K:=ℝ)).mpr small
    rw [Rat.cast_sub] at v
    have p : (0:ℝ) < ((D*B:ℕ):ℝ) := Nat.cast_pos.mpr db
    have h : (x:ℝ) ≤ Real.log ((R:ℝ)/((D*B:ℕ):ℝ)) := by
      rw [Real.log_div (Nat.cast_pos.mpr rp).ne' p.ne']
      linarith only [a,b,v]
    have ratpos : (0:ℝ) < (R:ℝ)/((D*B:ℕ):ℝ) := div_pos (Nat.cast_pos.mpr rp) p
    have mul := (le_div_iff₀ p).mp ((Real.le_log_iff_exp_le ratpos).mp h)
    push_cast at mul
    linarith only [mul]
  · have v := (Rat.cast_le (K:=ℝ)).mpr exactBound
    push_cast only [Rat.cast_mul,Rat.cast_natCast] at v
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (expPoint_sound 16 x).2 (Nat.cast_nonneg D)) (Nat.cast_nonneg B)).trans v

/-- The endpoints of a short harmonic slice are close enough to compare their log ratio directly. -/
def mass (a b x : ℚ) : Bool :=
  decide (1 ≤ b/a ∧ x ≤ (nearLog 5 (b/a)).lo) ||
  decide ((expPoint 16 x).hi*a ≤ b)

theorem mass_sound {a b x : ℚ} (ap : 0 < a) (bp : 0 < b) (ok : mass a b x=true) :
    (x:ℝ) ≤ Real.log ((b:ℝ)/a) := by
  simp only [mass,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨cover,lower⟩ | test
  · have h := ((Rat.cast_le (K:=ℝ)).mpr lower).trans (nearLog_sound 5 cover).1
    simpa only [Rat.cast_div] using h
  · have test' := (Rat.cast_le (K:=ℝ)).mpr test
    rw [Rat.cast_mul] at test'
    have num := (mul_le_mul_of_nonneg_right (expPoint_sound 16 x).2 (Rat.cast_nonneg.mpr ap.le)).trans test'
    exact (Real.le_log_iff_exp_le (div_pos (Rat.cast_pos.mpr bp) (Rat.cast_pos.mpr ap))).mpr
      ((le_div_iff₀ (Rat.cast_pos.mpr ap)).mpr num)

#print axioms fits_sound
#print axioms mass_sound
end ClosedCusp.FastCofactor
