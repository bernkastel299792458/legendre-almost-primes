import LegendreP2.Proofs.H27a.PricePieces
import LegendreP2.Proofs.G27.PriceQueries
import LegendreP2.Proofs.G27.BadCheck

/-! S8 §3. Check a piecewise affine envelope at the original fine
rectangle level and attach the previously certified layer-64 tail. -/
namespace LegendreP2.Proofs.H27a.Price
open LegendreP2.Skeleton Finset

set_option maxRecDepth 8192

def normHeight (t : Table) (n j : ℕ) : ℚ := height t n j / scale

theorem checks {t : Table} {depth : ℕ} (v : Valid t depth) (hd : 1 ≤ depth) :
    G11.RosserGridChecks ℚ grid depth K (normHeight t) := by
  constructor
  · intro n j
    exact div_nonneg (height_nn ..) (by norm_num)
  · intro j hj he
    have ck := (v 1 (by decide) hd (j/m) (by dsimp [grid,coarse,m] at *; omega)).2.1
      rfl (by dsimp [grid,coarse,m] at *; omega)
    have h := firstGap_sound ck (subcol_bounds j)
    unfold firstGap at h
    rw [fineIndex_sub] at h
    have jp : 0 < (j:ℚ) := Nat.cast_pos.mpr (by dsimp [grid,coarse,m] at hj; omega)
    change _ ≤ height t 1 j / scale
    change 0 ≤ (j:ℚ)*(height t 1 j+scale)-3*K*grid*scale at h
    unfold G11.gridPoint
    field_simp
    norm_num only [K,grid,coarse,m,scale] at h ⊢
    linarith only [h]
  · intro n hn hdepth j hj he
    have ha : 2*grid ≤ j := by split at hj <;> dsimp [grid,coarse,m] at * <;> omega
    have hstart : (if Odd (n+1) then 3*coarse else 2*coarse) ≤ j/m := by
      split at hj <;> rename_i h <;> simp [h] <;> dsimp [grid,coarse,m] at * <;> omega
    have hlim : j/m < (n+1+2)*coarse := by dsimp [grid,coarse,m] at *; omega
    have ck := (v (n+1) (by omega) hdepth (j/m) hlim).2.2.1 (by omega) hstart
    have h := directGap_sound ck (subcol_bounds j)
    simp only [directGap,fineIndex_sub,Nat.add_sub_cancel] at h
    have hv : (j-grid)/m = j/m-coarse := by dsimp [grid,coarse,m] at *; omega
    have hm : subcol (j-grid) = subcol j := by
      unfold subcol
      have rem : (j-grid)%m = j%m := by
        change 2*(128*256) ≤ j at ha
        change (j-128*256)%256 = j%256
        omega
      rw [rem]
    have atom : line (t n (j/m-coarse)) (subcol j) = height t n (j-grid) := by
      rw [height,hv,hm]
    have suff : suffix (t n (j/m-coarse)) (subcol j) = cumulative t n (j-grid) := by
      rw [cumulative,hv,hm]
    rw [atom,suff] at h
    change 0 ≤ (j:ℚ)*(height t (n+1) j-(K-1)*height t n (j-grid))-K*cumulative t n (j-grid)/2 at h
    have hs := sum_le_cumulative v hn hdepth.le (j-grid) ((n+3)*grid-j)
      (by dsimp [grid,coarse,m] at *; omega)
    have jp : 0 < (j:ℚ) := Nat.cast_pos.mpr (by dsimp [grid,coarse,m] at ha; omega)
    unfold G11.gridDirectPrice G11.gridPoint normHeight
    rw [← sum_div]
    field_simp
    norm_num only [K,grid,coarse,m,scale] at h hs ⊢
    nlinarith only [h,hs]
  · intro n hn hdepth ho j hj he
    have hlim : j/m < (n+1+2)*coarse := by dsimp [grid,coarse,m] at *; omega
    have ck := (v (n+1) (by omega) hdepth (j/m) hlim).2.2.2 (by omega) ho
      (by dsimp [grid,coarse,m] at *; omega) (by dsimp [grid,coarse,m] at *; omega)
    have h := shortGap_sound ck (subcol_bounds j)
    unfold shortGap at h
    rw [fineIndex_sub] at h
    have hp : (0:ℚ) < j := Nat.cast_pos.mpr (by dsimp [grid,coarse,m] at hj; omega)
    have hc : height t (n+1) (3*grid) = (t (n+1) (3*coarse)).l := by
      norm_num [height,subcol,line,grid,coarse,m]
    change 0 ≤ (j:ℚ)*height t (n+1) j-3*K*grid*(t (n+1) (3*coarse)).l at h
    unfold G11.gridPoint normHeight
    rw [hc]
    field_simp
    norm_num only [K,grid,coarse,m,scale] at h ⊢
    linarith only [h]

theorem lookup {t : Table} {depth n : ℕ} (v : Valid t depth) (hn : 1 ≤ n) (hd : n ≤ depth)
    {s : ℚ} (hs : 2 ≤ s) :
    lossLayer (100027/100000) n (s:ℝ) ≤ (normHeight t n ⌊(grid:ℚ)*s⌋₊:ℝ) := by
  let j := ⌊(grid:ℚ)*s⌋₊
  have gpos : (0:ℝ) < grid := by norm_num [grid,coarse,m]
  have gj : 2*grid ≤ j := Nat.le_floor (by push_cast; nlinarith)
  have lb : (j:ℝ) ≤ (grid:ℝ)*(s:ℝ) := by
    exact_mod_cast (show (j:ℚ) ≤ (grid:ℚ)*s from Nat.floor_le (by positivity : 0 ≤ (grid:ℚ)*s))
  have ub : (grid:ℝ)*(s:ℝ) < (j:ℝ)+1 := by
    exact_mod_cast (Nat.lt_floor_add_one ((grid:ℚ)*s))
  have h := G11.rosserGrid_sound (by decide : 0 < grid) (by norm_num : (1:ℝ) ≤ (K:ℝ))
    (checks v (hn.trans hd)).castReal n hn hd j (by split <;> omega) (s:ℝ)
    ((div_le_iff₀ gpos).mpr (by simpa only [mul_comm] using lb))
    ((lt_div_iff₀ gpos).mpr (by simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using ub))
  simpa only [K,j,Rat.cast_div,Rat.cast_ofNat] using h

end LegendreP2.Proofs.H27a.Price
