import LegendreP2.Proofs.H27a.FastWheelAudit

/-! S8 §3 and S7 §4. Lookup replaces repeated exponential calculations in
the four-step support bound of the marked column. The bound remains valid
at arbitrary rational cutoffs. -/
namespace LegendreP2.Proofs.H27a
set_option maxHeartbeats 2000000

private def fastWheel (v : ℚ) : ℚ :=
  let k := ⌊16*v⌋₊
  if 144 ≤ k ∧ k < 2576 ∧ (k:ℚ)/16 = v then wheel16 k else 1

private theorem fastWheel_sound (v : ℚ) : wheelCost v ≤ fastWheel v := by
  unfold fastWheel
  dsimp only
  split_ifs with h
  · exact (congrArg wheelCost h.2.2.symm).le.trans (wheel16_sound _ ⟨h.1,h.2.1⟩)
  · unfold wheelCost
    split_ifs
    · exact min_le_left .. 
    · exact le_rfl

def fastSupport16 (s v : ℚ) : ℕ → ℚ
  | 0 => fastWheel v
  | j+1 => if 0 < v then min (fastWheel v) ((fastSupport16 s (v-s) j*(s+2)+1)/v) else 1

theorem supportCost_le_fastSupport16 (s v : ℚ) (hs : 0 ≤ s) (j : ℕ) :
    supportCost s v j ≤ fastSupport16 s v j := by
  induction j generalizing v with
  | zero => exact fastWheel_sound v
  | succ j ih =>
    simp only [supportCost,fastSupport16]
    split_ifs with hv
    · apply min_le_min (fastWheel_sound v)
      apply div_le_div_of_nonneg_right _ hv.le
      exact add_le_add (mul_le_mul_of_nonneg_right (ih (v-s))
        (add_nonneg hs (by norm_num : (0:ℚ) ≤ 2))) (le_refl 1)
    · exact le_rfl

end LegendreP2.Proofs.H27a
