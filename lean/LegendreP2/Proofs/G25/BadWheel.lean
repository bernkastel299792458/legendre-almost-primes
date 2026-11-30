import LegendreP2.Skeleton.Low

/-! S9 §6. Uniform upper bound for the 30-wheel on actual quotient blocks.
    Eight of each thirty successive integers are coprime to 30. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset

private theorem thirty_count (j : Fin 30) :
    (∑ i ∈ range 30, if (i+j.val).Coprime 30 then 1 else 0 : ℕ) = 8 := by
  revert j
  decide +kernel

private theorem full_periods (j : Fin 30) (k : ℕ) :
    (∑ i ∈ range (30*k), if (i+j.val).Coprime 30 then 1 else 0 : ℕ) = 8*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.mul_succ]
    apply congrArg (8*k + ·)
    apply Eq.trans _ (thirty_count j)
    apply sum_congr rfl
    intro i _
    simp only [show 30*k+i+j.val = (i+j.val)+30*k by omega, Nat.coprime_add_mul_left_left]

/-- At most eight survivors per complete period with at most thirty more
positions after the last complete period. The bound holds at every phase. -/
theorem wheelCap_thirty (B : ℕ) : wheelCap 30 B ≤ 8*(B/30)+30 := by
  unfold wheelCap
  apply Finset.sup_le_iff.mpr
  intro j hj
  let r : Fin 30 := ⟨j, mem_range.mp hj⟩
  have hcount : (∑ i ∈ range B, if (i+j).Coprime 30 then 1 else 0 : ℕ) =
      ((range B).filter (fun i => (i+j).Coprime 30)).card := by
    simpa only [Nat.cast_id] using sum_boole (R := ℕ) (fun i => (i+j).Coprime 30) (range B)
  rw [← hcount]
  have partition : B = 30*(B/30) + B%30 := by omega
  conv_lhs => rw [partition, sum_range_add]
  rw [full_periods r]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range (B%30), (1:ℕ) := by
      apply sum_le_sum
      intro i _
      split <;> decide
    _ ≤ 30 := by simp; omega

end LegendreP2.Proofs.G25
