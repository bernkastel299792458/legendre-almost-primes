import LegendreP2.Proofs.G28.WheelDiscrepancy

/-! U2t, S7 §I. Check integer extrema of the density error over a complete
wheel period. A slice starts with a proposed value of the error and tests the
error at each successive endpoint. Contiguous verified slices can be joined. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28

def wheelError (M phi n : ℕ) : ℤ :=
  (M : ℤ) * wheelCount M 1 n - (phi : ℤ) * n

def wheelIncrement (M phi n : ℕ) : ℤ :=
  (if (n + 1).Coprime M then (M : ℤ) else 0) - phi

theorem wheelError_succ (M phi n : ℕ) :
    wheelError M phi (n+1) = wheelError M phi n + wheelIncrement M phi n := by
  have h : wheelCount M 1 (n+1) =
      wheelCount M 1 n + (if (n+1).Coprime M then 1 else 0) := by
    simp only [wheelCount, Finset.card_filter, Finset.sum_range_succ, Nat.add_comm 1 n]
  unfold wheelError wheelIncrement
  rw [h]
  split <;> push_cast <;> ring

def wheelSlice (M phi : ℕ) (lo hi : ℤ) : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, e, last => decide (e = last ∧ lo ≤ e ∧ e ≤ hi)
  | k+1, j, e, last => decide (lo ≤ e ∧ e ≤ hi) &&
      wheelSlice M phi lo hi k (j+1) (e + wheelIncrement M phi j) last

/-- Every offset in the closed slice is covered, including both endpoints. -/
def SliceBound (M phi : ℕ) (lo hi : ℤ) (left right : ℕ) (endError : ℤ) : Prop :=
  wheelError M phi right = endError ∧
  ∀ j, left ≤ j → j ≤ right → lo ≤ wheelError M phi j ∧ wheelError M phi j ≤ hi

private theorem slice_sound (M phi : ℕ) (lo hi : ℤ) (len left : ℕ) (last : ℤ)
    (ok : wheelSlice M phi lo hi len left (wheelError M phi left) last = true) :
    SliceBound M phi lo hi left (left+len) last := by
  induction len generalizing left with
  | zero =>
    simp only [wheelSlice, decide_eq_true_eq] at ok
    refine ⟨by simpa using ok.1, ?_⟩
    intro j h₁ h₂
    have : j = left := by omega
    simpa only [this] using ok.2
  | succ k ih =>
    simp only [wheelSlice, Bool.and_eq_true, decide_eq_true_eq, ← wheelError_succ] at ok
    obtain ⟨hend, htail⟩ := ih (left+1) ok.2
    have he : left + 1 + k = left + (k+1) := by omega
    rw [he] at hend htail
    refine ⟨hend, fun j hj hk => ?_⟩
    by_cases eq : j = left
    · exact eq ▸ ok.1
    · exact htail _ (by omega) hk

theorem wheelSlice_extend (M phi : ℕ) (lo hi : ℤ) (left len : ℕ) (a b : ℤ)
    (previous : SliceBound M phi lo hi 0 left a)
    (ok : wheelSlice M phi lo hi len left a b = true) :
    SliceBound M phi lo hi 0 (left+len) b := by
  rw [← previous.1] at ok
  obtain ⟨endpoint, part⟩ := slice_sound _ _ _ _ _ _ _ ok
  refine ⟨endpoint, fun j hj hn => ?_⟩
  by_cases h : j ≤ left
  · exact previous.2 _ hj h
  · exact part _ (by omega) hn

theorem wheelSlice_zero (M phi : ℕ) (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    SliceBound M phi lo hi 0 0 0 := by
  have hz : wheelError M phi 0 = 0 := by simp [wheelError, wheelCount]
  refine ⟨hz, fun j _ hj => ?_⟩
  have hj' : j = 0 := by omega
  simpa only [hj', hz] using And.intro hlo hhi

theorem wheelPrefix_sound (M phi : ℕ) (lo hi : ℤ) (positive : 0 < M)
    (slices : SliceBound M phi lo hi 0 M 0) : WheelPrefixBounds M phi lo hi := by
  have endpoint := slices.1
  unfold wheelError at endpoint
  have hm : (0 : ℤ) < M := by exact_mod_cast positive
  have eq : (wheelCount M 1 M : ℤ) = phi := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    linarith only [endpoint, mul_comm (phi : ℤ) (M : ℤ)]
  exact ⟨by exact_mod_cast eq, fun j => slices.2 j (Nat.zero_le _) j.isLt.le⟩

#print axioms wheelSlice_extend
#print axioms wheelPrefix_sound
end LegendreP2.Proofs.H28
