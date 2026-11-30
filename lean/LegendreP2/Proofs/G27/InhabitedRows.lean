import LegendreP2.Proofs.G27.MiddleData

/-! Domain and margin audit for U1a–d. Every recorded real slab contains
the logarithm of an actual integer square, including both rows at 200
and the terminal ray. The two minima measure different inequalities. -/

namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

noncomputable def firstWindow (r : BandRow) : ℕ := ⌈Real.exp ((r.lo : ℝ)/2)⌉₊

private def rowHasRoom (r : BandRow) : Bool :=
  decide (2 ≤ r.lo) && r.hi.all (fun u => decide (r.lo+1 ≤ u))

set_option maxRecDepth 20000 in
private theorem upperRowRoom (stage : UpperStage) : stage.rows.all rowHasRoom = true := by
  cases stage <;> decide +kernel

theorem upperRow_has_window (stage : UpperStage) (r : BandRow) (hr : r ∈ stage.rows) :
    1 ≤ firstWindow r ∧ r.Contains (logX (firstWindow r)) := by
  have hroom := List.all_eq_true.mp (upperRowRoom stage) r hr
  simp only [rowHasRoom, Bool.and_eq_true, decide_eq_true_eq] at hroom
  have hlo : (2 : ℝ) ≤ r.lo := by exact_mod_cast hroom.1
  let x := (r.lo : ℝ) / 2
  have hx : 2 ≤ Real.exp x := (show 2 ≤ x + 1 by dsimp [x]; linarith).trans (Real.add_one_le_exp x)
  have hlow : Real.exp x ≤ (firstWindow r : ℝ) := Nat.le_ceil _
  have hhigh : (firstWindow r : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hn : (0:ℝ) < firstWindow r := (Real.exp_pos x).trans_le hlow
  have hloglo := (Real.le_log_iff_exp_le hn).mpr hlow
  have hloghi : Real.log (firstWindow r) ≤ x + 1/2 := by
    apply (Real.log_le_iff_le_exp hn).mpr
    rw [Real.exp_add]
    have hhalf := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/2:ℝ)) (Real.exp_pos x).le
    linarith
  refine ⟨by exact_mod_cast (show (1:ℝ) ≤ firstWindow r by linarith), ?_⟩
  simp only [BandRow.Contains, logX, Real.log_pow, Nat.cast_ofNat]
  constructor
  · dsimp [x] at hloglo
    linarith
  · intro u hu
    have he : r.hi = some u := Option.mem_def.mp hu
    have hh := hroom.2
    rw [he] at hh
    have huq : r.lo + 1 ≤ u := of_decide_eq_true hh
    have huR : (r.lo:ℝ) + 1 ≤ u := by exact_mod_cast huq
    dsimp [x] at hloghi
    linarith

set_option maxRecDepth 20000 in
theorem minUpperMargin (stage : UpperStage) :
    stage.rows.all (fun r => decide (6007/100000000 ≤ r.grant-r.cost)) = true ∧
      (let r := middleRow ⟨54, by decide⟩; r.grant - r.cost = 6007/100000000) := by
  cases stage <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem minMiddleRounding :
    (∀ i : MiddleIndex, 961/25000000000000 ≤ (middleReceipt i).root + (middleReceipt i).marked -
      (middleReceipt i).bad - (middleRow i).grant) ∧
    (let i : MiddleIndex := ⟨24, by decide⟩
     (middleReceipt i).root + (middleReceipt i).marked - (middleReceipt i).bad -
       (middleRow i).grant = 961/25000000000000) := by
  decide +kernel

end LegendreP2.Proofs.G27
