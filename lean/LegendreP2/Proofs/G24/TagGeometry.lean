import LegendreP2.Skeleton.Low
import LegendreP2.Interval.Exp

/-! S9 PROOF §§5–6. Convert rational endpoints of a bad-square subinterval
into bounds for the integer window, the sieve cutoff and the log denominator. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton

structure TagCell where
  lo : ℚ
  hi : ℚ
  minN : ℕ
  maxN : ℕ
  cut : ℕ
  M : ℕ
  T : ℕ
  deriving Repr, DecidableEq

/-- The integer tests also allow rounded-in endpoints, since the actual n is integral. -/
def TagCell.Geometry (c : TagCell) (r : BandRow) : Prop :=
  0 < c.lo ∧ 0 < c.M ∧
  (c.minN : ℚ) - 1 < (Interval.expPoint 24 (c.lo / 2)).lo ∧
  (Interval.expPoint 24 (c.hi / 2)).hi < (c.maxN : ℚ) + 1 ∧
  (c.cut : ℚ) < (Interval.expPoint 24 (r.a * r.tau * c.lo)).lo

instance (c : TagCell) (r : BandRow) : Decidable (c.Geometry r) := by
  unfold TagCell.Geometry
  infer_instance

theorem TagCell.geometry_sound (c : TagCell) (r : BandRow) (n : ℕ) (hn : 1 ≤ n)
    (ha : r.Admissible) (hG : c.Geometry r)
    (hlo : (c.lo : ℝ) ≤ logX n) (hhi : logX n ≤ (c.hi : ℝ)) :
    c.minN ≤ n ∧ n ≤ c.maxN ∧ (c.cut : ℝ) < (r.kernel n).z ∧
      0 < r.tau * c.lo ∧ ((r.tau * c.lo : ℚ) : ℝ) ≤ Real.log (r.kernel n).D ∧
      Real.log (r.kernel n).D ≤ ((r.tau * c.hi : ℚ) : ℝ) := by
  obtain ⟨hcl, _, hm, hM, hz⟩ := hG
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hnlog : logX n / 2 = Real.log n := by
    simp [logX, Real.log_pow]
  have loExp := (Interval.expPoint_sound 24 (c.lo / 2)).1
  have hiExp := (Interval.expPoint_sound 24 (c.hi / 2)).2
  have zExp := (Interval.expPoint_sound 24 (r.a * r.tau * c.lo)).1
  push_cast at loExp hiExp zExp
  have loN : Real.exp ((c.lo : ℝ) / 2) ≤ n := by
    rw [← Real.exp_log hn']
    apply Real.exp_le_exp.mpr
    linarith
  have hiN : (n : ℝ) ≤ Real.exp ((c.hi : ℝ) / 2) := by
    rw [← Real.exp_log hn']
    apply Real.exp_le_exp.mpr
    linarith
  have tau := (Rat.cast_pos (K := ℝ)).mpr ha.2.1
  have a := (Rat.cast_pos (K := ℝ)).mpr (ha.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.2.2.1)
  have hlD : Real.log (r.kernel n).D = (r.tau : ℝ) * logX n := Real.log_exp _
  refine ⟨?_, ?_, ?_, mul_pos ha.2.1 hcl, ?_, ?_⟩
  · have hm' := ((Rat.cast_lt (K := ℝ)).mpr hm).trans_le (loExp.trans loN)
    push_cast at hm'
    have hnInt : c.minN < n+1 := by exact_mod_cast (show (c.minN : ℝ) < n + 1 by linarith)
    omega
  · have hM' := (hiN.trans hiExp).trans_lt ((Rat.cast_lt (K := ℝ)).mpr hM)
    push_cast at hM'
    have hnInt : n < c.maxN+1 := by exact_mod_cast hM'
    omega
  · change (c.cut : ℝ) < Real.exp _ ^ (r.a : ℝ)
    rw [← Real.exp_mul]
    have h := ((Rat.cast_lt (K := ℝ)).mpr hz).trans_le zExp
    push_cast at h
    apply h.trans_le (Real.exp_le_exp.mpr ?_)
    calc
      (r.a : ℝ) * r.tau * c.lo ≤ r.a * r.tau * logX n :=
        mul_le_mul_of_nonneg_left hlo (mul_pos a tau).le
      _ = _ := by ring
  all_goals rw [hlD, Rat.cast_mul]
  · exact mul_le_mul_of_nonneg_left hlo tau.le
  · exact mul_le_mul_of_nonneg_left hhi tau.le

end LegendreP2.Proofs.G24
