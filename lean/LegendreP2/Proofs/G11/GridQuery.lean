import LegendreP2.Proofs.G11.GridCertificate

/-! R4, R1 `audit_rosser_envelope` and S9 §3. Query a fixed-point table at
the left cell containing `s` and sum the selected parity through any row.
The usual certificate has grid `2048`, scale `2^180`, and depth `64`.
-/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

/-- Exact rational table sum in a column for the chosen side. -/
def roundedLayerSum (side : TreeSide) (g scale : ℕ) (K : ℚ) (col depth : ℕ) : ℚ :=
  ∑ n ∈ range (depth+1), if n % 2 = (if side = .lower then 0 else 1)
    then roundedRosserGrid g scale K n col else 0

theorem layerSum_le_rounded (side : TreeSide) (K : ℚ) (s : ℝ) (g scale depth : ℕ)
    (hg : 0 < g) (hscale : 0 < scale) (hK : 1 ≤ K)
    (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) :
    layerSum side (K : ℝ) s depth ≤
      (roundedLayerSum side g scale K ⌊(g : ℝ)*s⌋₊ depth : ℝ) := by
  let col := ⌊(g : ℝ)*s⌋₊
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hs1 : 1 ≤ s := by cases side <;> simp_all <;> linarith
  have hprod := mul_nonneg hg'.le (show 0 ≤ s by linarith)
  have left : (gridPoint g col : ℝ) ≤ s := (div_le_iff₀ hg').2 (by
    simpa only [mul_comm s] using Nat.floor_le hprod)
  have right : s < gridPoint g (col+1) := (lt_div_iff₀ hg').2 (by
    simpa only [Nat.cast_add_one, mul_comm s] using Nat.lt_floor_add_one ((g : ℝ)*s))
  have C := (roundedRosserGrid_checks g scale depth K hg hscale).castReal
  unfold layerSum roundedLayerSum
  push_cast
  apply sum_le_sum
  intro n hn
  by_cases hpar : n % 2 = (if side = .lower then 0 else 1)
  · simp only [if_pos hpar]
    cases n with
    | zero => simp [lossLayer, roundedRosserGrid]
    | succ k =>
      apply rosserGrid_sound hg (by exact_mod_cast hK) C (k+1) (by omega)
        (by have := mem_range.mp hn; omega) col ?_ s left right
      cases side with
      | lower =>
        have hno : ¬ Odd (k+1) := by
          rw [Nat.odd_iff]
          have hz : (k+1)%2 = 0 := by simpa using hpar
          omega
        rw [if_neg hno]
        apply Nat.le_floor
        push_cast
        have hs2 : 2 ≤ s := by simpa using hs
        linarith [mul_le_mul_of_nonneg_left hs2 hg'.le]
      | upper =>
        have ho : Odd (k+1) := by simpa [Nat.odd_iff] using hpar
        rw [if_pos ho]
        apply Nat.le_floor
        simpa using mul_le_mul_of_nonneg_left hs1 hg'.le
  · simp [hpar]

end LegendreP2.Proofs.G11
