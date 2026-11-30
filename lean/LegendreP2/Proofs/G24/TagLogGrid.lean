import LegendreP2.Interval.Exp
import Mathlib.Tactic

/-! S9 PROOF §6. A monotone table of integer thresholds for log buckets of
width 1/16. Each threshold is below a certified exponential lower endpoint. -/

namespace LegendreP2.Proofs.G24

private def logThresholds : Array ℕ := #[
  0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4,
  4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8, 8,
  9, 10, 10, 11, 12, 12, 13, 14, 15, 16, 17, 18,
  20, 21, 22, 24, 25, 27, 29, 31, 33, 35, 37, 39,
  42, 45, 48, 51, 54, 58, 61, 65, 70, 74, 79, 84,
  90, 95, 102, 108, 115, 123, 130, 139, 148, 157, 168, 179,
  190, 202, 215, 229, 244, 260, 277, 295, 314, 334, 356, 378,
  403, 429, 457, 486, 518, 551, 586, 624, 665, 708, 753, 802,
  854, 909, 967, 1030, 1096, 1167, 1242, 1322, 1408, 1498, 1595, 1698,
  1808, 1924, 2048, 2180, 2321, 2471, 2630, 2800, 2980, 3173, 3377, 3595,
  3827, 4074, 4337, 4616, 4914, 5231, 5569, 5928, 6310, 6717, 7150, 7612,
  8103, 8625, 9181, 9774, 10404, 11075, 11789, 12550, 13359, 14221, 15138, 16114,
  17154, 18260, 19438, 20691, 22026, 23447, 24959, 26568, 28282, 30106, 32048, 34115,
  36315, 38657, 41150, 43804, 46630, 49637, 52838, 56246, 59874, 63735, 67846, 72222,
  76879, 81838, 87116, 92734, 98715, 105082, 111859, 119073, 126753, 134928, 143630, 152893,
  162754, 173251, 184425, 196319, 208981, 222459, 236806, 252079, 268337, 285643, 304065, 323676,
  344551, 366773, 390428, 415608, 442413, 470946, 501320, 533652, 568070, 604707, 643707, 685223,
  729416, 776459, 826537, 879844, 936589, 996993, 1061294, 1129742, 1202604, 1280165, 1362729, 1450617,
  1544174, 1643765, 1749778, 1862629, 1982759, 2110636, 2246760, 2391664, 2545913, 2710110, 2884897, 3070957,
  3269017, 3479850, 3704281, 3943187, 4197501, 4468216, 4756392, 5063153, 5389698, 5737304, 6107328, 6501217,
  6920509, 7366844, 7841965, 8347728]

def logThreshold (j : ℕ) : ℕ := logThresholds[min j 255]!

set_option maxRecDepth 12000 in
private theorem threshold_steps :
    ∀ j : Fin 255, logThreshold j ≤ logThreshold ((j : ℕ)+1) := by decide +kernel

private theorem threshold_mono : Monotone logThreshold := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj : j < 255
  · exact threshold_steps ⟨j,hj⟩
  · change logThresholds[min j 255]! ≤ logThresholds[min (j+1) 255]!
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem threshold_exp : ∀ j : Fin 256,
    (logThreshold j : ℚ) ≤ (LegendreP2.Interval.expPoint 24 ((j:ℚ)/16)).lo := by decide +kernel

/-- Search 2^k consecutive threshold indices, returning the last if none fit. -/
def logSearch (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a =>
    if p ≤ logThreshold (a+2^k-1) then logSearch p k a
    else logSearch p k (a+2^k)

private theorem logSearch_range (p k a : ℕ) :
    a ≤ logSearch p k a ∧ logSearch p k a < a+2^k := by
  induction k generalizing a with
  | zero => simp [logSearch]
  | succ k ih =>
    simp only [logSearch, pow_succ]
    split
    · obtain ⟨hl,hr⟩ := ih a
      constructor <;> omega
    · obtain ⟨hl,hr⟩ := ih (a+2^k)
      constructor <;> omega

theorem logSearch_index_lt (p : ℕ) : logSearch p 8 0 < 256 :=
  (logSearch_range p 8 0).2

private theorem logSearch_first (p k a j : ℕ) (hl : a ≤ j) (hr : j < a+2^k)
    (hp : p ≤ logThreshold j) :
    p ≤ logThreshold (logSearch p k a) ∧ logSearch p k a ≤ j := by
  induction k generalizing a j with
  | zero =>
    simp only [pow_zero] at hr
    have e : a = j := by omega
    simpa [logSearch,e] using hp
  | succ k ih =>
    rw [pow_succ] at hr
    have hpow : 0 < 2^k := by positivity
    simp only [logSearch]
    split
    next hm =>
      by_cases hj : j < a+2^k
      · exact ih a j hl hj hp
      · obtain ⟨hh,hx⟩ := ih a (a+2^k-1) (by omega) (by omega) hm
        exact ⟨hh,by omega⟩
    next hm =>
      have hj : a+2^k ≤ j := by
        by_contra! h
        exact hm (hp.trans (threshold_mono (by omega)))
      exact ih (a+2^k) j hj (by omega) hp

def gridLogUpper (p : ℕ) (fallback : ℚ) : ℚ :=
  let j := logSearch p 8 0
  if p ≤ logThreshold j then min fallback ((j:ℚ)/16) else fallback

theorem gridLogUpper_le (p : ℕ) (fallback : ℚ) : gridLogUpper p fallback ≤ fallback := by
  unfold gridLogUpper
  dsimp only
  split <;> simp

theorem gridLogUpper_le_bucket (p j : ℕ) (fallback : ℚ) (hj : j < 256)
    (hp : p ≤ logThreshold j) : gridLogUpper p fallback ≤ (j:ℚ)/16 := by
  obtain ⟨hm,hs⟩ := logSearch_first p 8 0 j (Nat.zero_le _) (by simpa using hj) hp
  simp only [gridLogUpper, ite_eq_left hm]
  exact (min_le_right _ _).trans (by gcongr)

theorem gridLogUpper_sound (p : ℕ) (fallback : ℚ) (hp : 0 < p)
    (hf : Real.log (p:ℝ) ≤ (fallback:ℝ)) :
    Real.log (p:ℝ) ≤ (gridLogUpper p fallback : ℝ) := by
  unfold gridLogUpper
  dsimp only
  split
  next h =>
    rw [Rat.cast_min, le_min_iff]
    refine ⟨hf, ?_⟩
    let j := logSearch p 8 0
    have jlt : j < 256 := (logSearch_range p 8 0).2
    have ht := ((Rat.cast_le (K := ℝ)).mpr (threshold_exp ⟨j,jlt⟩)).trans
      (LegendreP2.Interval.expPoint_sound 24 ((j:ℚ)/16)).1
    apply (Real.log_le_iff_le_exp (by exact_mod_cast hp)).mpr
    exact (Nat.cast_le.mpr h).trans (by simpa only [Rat.cast_natCast] using ht)
  next => exact hf

end LegendreP2.Proofs.G24
