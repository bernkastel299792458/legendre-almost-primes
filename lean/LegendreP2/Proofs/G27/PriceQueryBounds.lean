import LegendreP2.Proofs.G27.PriceBook
import LegendreP2.Proofs.G27.PriceNorm

/-! S7 [339,340]. Convert the two finite Rosser layer certificates to a
uniform real bound at a rational query, including the tail of every layer sum. -/
namespace LegendreP2.Proofs.G27.RosserPrice
open LegendreP2.Skeleton Finset

structure Tables where
  coarseWords : ℕ → Array ℕ
  fineWords : ℕ → Array ℕ

namespace Tables

def coarse (t : Tables) : PriceBook := ⟨16, 64, t.coarseWords⟩

def fine (t : Tables) : PriceBook := ⟨256, 21, t.fineWords⟩

def NormChecks (t : Tables) : Prop := ∀ j : Fin 1056,
  32 ≤ j.val → normCheck (t.coarse.height 64 j.val) (10^9) (j.val / 16 + 1)

theorem coarseNorm (t : Tables) (cv : t.coarse.Valid) (cert : t.NormChecks) (u : ℝ) (hu : 2 ≤ u) :
    lossLayer (100027/100000) 64 u ≤ (1/1000000)*rosserH u := by
  by_cases hu66 : u < 66
  · let j := ⌊u*16⌋₊
    have hp : 0 ≤ u*16 := by linarith
    have h32 : 32 ≤ j := Nat.le_floor (by push_cast; linarith)
    have h1056 : j < 1056 := (Nat.floor_lt hp).mpr (by push_cast; linarith)
    have hl := Nat.floor_le hp
    have hr := Nat.lt_floor_add_one (u*16)
    change (j:ℝ) ≤ u*16 at hl
    change u*16 < (j:ℝ)+1 at hr
    have ht := PriceBook.lookup (b:=t.coarse) cv (by change 0 < 16; decide)
      (n:=64) (by decide) (le_refl 64) (s:=u) (j:=j) (by
        change (if Odd 64 then 16 else 2*16) ≤ j
        rw [if_neg (by decide : ¬ Odd (64:ℕ))]
        exact h32)
      (by change (j:ℝ)/16 ≤ u; linarith)
      (by change u < ((j+1:ℕ):ℝ)/16; push_cast; linarith)
    have hm : (j:ℝ)+1 ≤ 16*((j/16+1:ℕ):ℝ) := by exact_mod_cast (show j+1 ≤ 16*(j/16+1) by omega)
    have h3 : (3:ℕ) ≤ j/16+1 := by omega
    have hn := node_norm _ _ _ (by omega : 0 < j/16+1)
      (cert ⟨j,h1056⟩ h32)
    apply ht.trans (hn.trans ?_)
    norm_num only [Nat.cast_pow, Nat.cast_ofNat, show (10:ℝ)^9/10^15 = 1/1000000 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact cell_majorant u _ hu (by exact_mod_cast h3) (by linarith)
  · rw [lossLayer_cutoff _ _ _ (by norm_num; linarith)]
    unfold rosserH
    split_ifs <;> positivity

def bookAt (t : Tables) (n : ℕ) : PriceBook := if n ≤ 21 then t.fine else t.coarse

def costAt (t : Tables) (s : ℚ) (n : ℕ) : ℚ :=
  let b := t.bookAt n
  (b.height n ⌊s*b.grid⌋₊ : ℚ) / 2^180

def price (t : Tables) (side : TreeSide) (s : ℚ) : ℚ :=
  (∑ n ∈ range 65, if n%2 = (if side = .lower then 0 else 1) then t.costAt s n else 0) + 1/20000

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
  simpa only [costAt, PriceBook.realHeight, Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_ofNat] using h

theorem price_sound (t : Tables) (cv : t.coarse.Valid) (fv : t.fine.Valid) (cert : t.NormChecks)
    (rs : RosserAPI) (side : TreeSide) (s cap : ℚ) (hs : 2 ≤ s)
    (hc : t.price side s ≤ cap) (j : ℕ) :
    layerSum side (100027/100000) (s:ℝ) j ≤ (cap:ℝ) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have head : layerSum side (100027/100000) (s:ℝ) 64 ≤
      ((∑ n ∈ range 65, if n%2 = (if side = .lower then 0 else 1) then t.costAt s n else 0 : ℚ):ℝ) := by
    unfold layerSum
    push_cast
    apply sum_le_sum
    intro n hn
    split_ifs <;> first | exact cost_sound t cv fv s hs n (by have := mem_range.mp hn; omega) | norm_num
  have tail := rs.tail side (100027/100000) s (1/1000000) j (by norm_num)
    (by cases side <;> simp <;> linarith) (by norm_num) (t.coarseNorm cv cert)
  have hH : rosserH (s:ℝ) ≤ 1 := by
    have he : Real.exp (-(s:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    unfold rosserH
    split_ifs with h2 h3
    · exact Real.exp_le_one_iff.mpr (by norm_num)
    · exact he
    · apply (div_le_one (by linarith)).mpr
      linarith
  apply le_trans tail
  apply le_trans _ (Rat.cast_le.mpr hc)
  rw [price, Rat.cast_add]
  apply add_le_add head
  let q : ℝ := if side = .lower then 0.99^2 else 0.99
  have hq : 0 ≤ q := by dsimp only [q]; split <;> norm_num
  calc
    _ ≤ (1/1000000 : ℝ) * 1 * q / (1-0.99^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (by norm_num)) hq) (by norm_num)
    _ ≤ _ := by dsimp only [q]; split <;> norm_num

end Tables
end LegendreP2.Proofs.G27.RosserPrice
