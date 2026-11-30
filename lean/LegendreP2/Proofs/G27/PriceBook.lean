import LegendreP2.Proofs.G27.PriceRectangles

/-! S7 [339,340]. A certificate stores row suffix sums in base 2^208.
Consecutive differences give individual heights. All rounding, strict
endpoints and the short branch at 3 are checked before querying a row. -/

namespace LegendreP2.Proofs.G27.RosserPrice
open Finset LegendreP2.Skeleton

structure PriceBook where
  grid : ℕ
  depth : ℕ
  words : ℕ → Array ℕ

namespace PriceBook

def suffix (b : PriceBook) (n j : ℕ) : ℕ :=
  (((b.words n)[j / 16]?.getD 0) >>> (208 * (j % 16))) % 2^208

def height (b : PriceBook) (n j : ℕ) := b.suffix n j - b.suffix n (j+1)

def Cell (b : PriceBook) (n j : ℕ) : Prop :=
  let g := b.grid
  b.suffix n (j+1) ≤ b.suffix n j ∧
    (n = 1 → g ≤ j → 3*100027*g*2^180 ≤ (b.height 1 j+2^180)*100000*j) ∧
    (2 ≤ n → (if Odd n then 3*g else 2*g) ≤ j →
      27*j*b.height (n-1) (j-g) + 100027*b.suffix (n-1) (j-g) ≤
        100000*j*b.height n j) ∧
    (2 ≤ n → Odd n → g ≤ j → j < 3*g →
      3*100027*g*b.height n (3*g) ≤ 100000*j*b.height n j)

instance (b : PriceBook) (n j : ℕ) : Decidable (b.Cell n j) := by unfold Cell; infer_instance

def rowOK (b : PriceBook) (n : ℕ) : Bool :=
  (List.range ((n+2)*b.grid)).all fun j => decide (b.Cell n j)

def Valid (b : PriceBook) := ∀ k : Fin b.depth, b.rowOK (k.val+1) = true

private theorem checkedCell {b : PriceBook} (h : b.Valid) {n j : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ b.depth) (hj : j < (n+2)*b.grid) : b.Cell n j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact of_decide_eq_true <| List.all_eq_true.mp (h ⟨n,by omega⟩) j (List.mem_range.mpr hj)

private theorem sum_le_suffix {b : PriceBook} (h : b.Valid) {n : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ b.depth) (k m : ℕ) (hend : k+m ≤ (n+2)*b.grid) :
    ∑ i ∈ range m, b.height n (k+i) ≤ b.suffix n k := by
  suffices (∑ i ∈ range m, b.height n (k+i)) + b.suffix n (k+m) ≤ b.suffix n k by omega
  induction m with
  | zero => simp
  | succ m ih =>
    have hmono := (checkedCell h hn hd (j:=k+m) (by omega)).1
    have hadd := Nat.sub_add_cancel hmono
    rw [sum_range_succ]
    unfold height at *
    rw [← Nat.add_assoc k m 1]
    omega

noncomputable def realHeight (b : PriceBook) (n j : ℕ) : ℝ := b.height n j / (2:ℝ)^180

theorem gridChecks {b : PriceBook} (h : b.Valid) (hg : 0 < b.grid) (hd : 1 ≤ b.depth) :
    RosserGridChecks ℝ b.grid b.depth (100027/100000) b.realHeight := by
  constructor
  · intro n j; unfold realHeight; positivity
  · intro j hj he
    have q := (checkedCell h le_rfl hd (j:=j) (by simpa using he)).2.1 rfl hj
    have q' : 3*100027*(b.grid:ℝ)*2^180 ≤ (b.height 1 j+2^180:ℝ)*100000*j := by exact_mod_cast q
    have hj' : (0:ℝ) < j := by exact_mod_cast hg.trans_le hj
    unfold gridPoint realHeight
    field_simp
    linarith only [q']
  · intro n hn hdepth j hstart hend
    have q := (checkedCell h (n:=n+1) (by omega) (by omega) (j:=j) hend).2.2.1
      (by omega) hstart
    have hjg : b.grid ≤ j := by split at hstart <;> omega
    have hj' : (0:ℝ) < j := by exact_mod_cast hg.trans_le hjg
    have q' : 27*(j:ℝ)*b.height n (j-b.grid) + 100027*b.suffix n (j-b.grid) ≤
        100000*j*b.height (n+1) j := by exact_mod_cast q
    have hr := sum_le_suffix h hn hdepth.le (j-b.grid) ((n+3)*b.grid-j) (by
      simp only [Nat.add_mul] at hend ⊢
      omega)
    have hr' : (∑ i ∈ range ((n+3)*b.grid-j), (b.height n (j-b.grid+i) : ℝ)) ≤
        b.suffix n (j-b.grid) := by exact_mod_cast hr
    unfold gridDirectPrice realHeight gridPoint
    rw [← sum_div]
    have hg' : (0:ℝ) < b.grid := by exact_mod_cast hg
    field_simp [ne_of_gt hg', ne_of_gt hj']
    linarith only [q', hr']
  · intro n hn hdepth ho j hj he
    have hend := he.trans_le (Nat.mul_le_mul_right b.grid (show 3 ≤ n+1+2 by omega))
    have q := (checkedCell h (n:=n+1) (by omega) (by omega) hend).2.2.2
      (by omega) ho hj he
    have q' : 3*100027*(b.grid:ℝ)*b.height (n+1) (3*b.grid) ≤
        100000*j*b.height (n+1) j := by exact_mod_cast q
    have hj' : (0:ℝ) < j := by exact_mod_cast hg.trans_le hj
    unfold realHeight gridPoint
    field_simp
    linarith only [q']

theorem lookup {b : PriceBook} (h : b.Valid) (hg : 0 < b.grid) {n : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ b.depth) {s : ℝ} {j : ℕ}
    (hj : (if Odd n then b.grid else 2*b.grid) ≤ j)
    (hl : gridPoint b.grid j ≤ s) (hr : s < gridPoint b.grid (j+1)) :
    lossLayer (100027/100000) n s ≤ b.realHeight n j :=
  rosserGrid_sound hg (by norm_num) (gridChecks h hg (hn.trans hd)) _ hn hd _ hj _ hl hr

end PriceBook
end LegendreP2.Proofs.G27.RosserPrice
