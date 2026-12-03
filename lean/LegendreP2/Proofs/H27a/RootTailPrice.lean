import LegendreP2.Proofs.G27.PriceQueries
import LegendreP2.Proofs.G27.BadCheck

/-! S7 EXTENSION_PROOF §4. Keep the exponential factor in the original
64-layer G27 mixed-grid tail. This bound uses the existing layer tables. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton G27.RosserPrice G27.RosserPrice.Tables Finset
private def rootBooks : Tables := ⟨Coarse.words,Fine.words⟩
private theorem cost_sound (t : Tables) (cv : t.coarse.Valid) (fv : t.fine.Valid) (s : ℚ) (hs : 2 ≤ s) (n : ℕ) (hn : n ≤ 64) :
    lossLayer (100027/100000) n (s:ℝ) ≤ (t.costAt s n : ℝ) := by
  by_cases hz : n=0
  · subst n
    simp only [lossLayer, costAt, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    positivity
  let b := t.bookAt n
  let j := ⌊s*b.grid⌋₊
  have hb : b.Valid ∧ 0 < b.grid ∧ n ≤ b.depth := by
    dsimp only [b,bookAt]
    split_ifs with h
    · exact ⟨fv, by change 0 < 256; decide, h⟩
    · exact ⟨cv, by change 0 < 16; decide, hn⟩
  have hg' : (0:ℝ) < b.grid := by exact_mod_cast hb.2.1
  have hs2 : 2*b.grid ≤ j := by
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  have hs0 : 0 ≤ s*(b.grid:ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hleft : (j:ℝ) ≤ (s:ℝ)*b.grid := by
    exact_mod_cast (show (j:ℚ) ≤ s*b.grid from Nat.floor_le hs0)
  have hright : (s:ℝ)*b.grid < (j:ℝ)+1 := by
    exact_mod_cast (show s*b.grid < (j:ℚ)+1 from Nat.lt_floor_add_one _)
  have h := PriceBook.lookup hb.1 hb.2.1 (n:=n) (by omega) hb.2.2 (j:=j) (s:=(s:ℝ))
    (by split <;> omega)
    ((div_le_iff₀ hg').mpr hleft)
    ((lt_div_iff₀ hg').mpr (by simpa using hright))
  simpa only [Tables.costAt, PriceBook.realHeight, Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_ofNat] using h


private def fastCost (s : ℚ) (n : ℕ) : ℚ :=
  let b := rootBooks.bookAt n
  (b.divisionHeight n ⌊s*b.grid⌋₊ : ℚ)/2^180

def rootTailPrice (side : TreeSide) (s : ℚ) : ℚ :=
  (∑ n ∈ range 65, if n%2 = (if side = .lower then 0 else 1) then fastCost s n else 0) +
  1/(20000*G27.badExpLower s)

theorem rootTailPrice_sound (rs : RosserAPI) (side : TreeSide) (s cap : ℚ) (hs : 2 ≤ s)
    (hpos : 0 < G27.badExpLower s) (hc : rootTailPrice side s ≤ cap) (j : ℕ) :
    layerSum side (100027/100000) (s:ℝ) j ≤ (cap:ℝ) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have head : layerSum side (100027/100000) (s:ℝ) 64 ≤
      ((∑ n ∈ range 65, if n%2 = (if side = .lower then 0 else 1) then fastCost s n else 0 : ℚ):ℝ) := by
    unfold layerSum
    push_cast
    apply sum_le_sum
    intro n hn
    have bound : lossLayer (100027/100000) n (s:ℝ) ≤ (fastCost s n:ℝ) := by
      simpa only [fastCost,Tables.costAt,PriceBook.divisionHeight_eq] using
        cost_sound rootBooks Coarse.checked Fine.checked s hs n (by have := mem_range.mp hn; omega)
    split_ifs <;> first | exact bound | norm_num
  have tail := rs.tail side (100027/100000) s (1/1000000) j (by norm_num)
    (by cases side <;> simp <;> linarith) (by norm_num) G27.RosserPrice.coarseNorm
  have hH : rosserH (s:ℝ) ≤ Real.exp (-(s:ℝ)) := by
    unfold rosserH
    split_ifs with h2 h3
    · have heq : (s:ℝ) = 2 := le_antisymm h2 hs'
      rw [heq]
    · exact le_rfl
    · apply (div_le_iff₀ (by linarith : (0:ℝ) < s)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h3)) (Real.exp_pos (-(s:ℝ))).le]
  have hp : (0:ℝ) < G27.badExpLower s := Rat.cast_pos.mpr hpos
  have hh : rosserH (s:ℝ) ≤ 1/(G27.badExpLower s:ℝ) := by
    apply hH.trans
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hp (G27.badExpLower_sound s)
  apply tail.trans
  apply le_trans _ (Rat.cast_le.mpr hc)
  rw [rootTailPrice,Rat.cast_add]
  apply add_le_add head
  let q : ℝ := if side = .lower then 0.99^2 else 0.99
  have hq : 0 ≤ q := by dsimp only [q]; split <;> norm_num
  calc
    _ ≤ (1/1000000:ℝ) * (1/(G27.badExpLower s:ℝ)) * q / (1-0.99^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by norm_num)) hq) (by norm_num)
    _ ≤ _ := by
      push_cast
      dsimp only [q]
      split <;> field_simp <;> norm_num

end LegendreP2.Proofs.H27a
