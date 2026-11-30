import LegendreP2.Proofs.G27.PriceBlockChecks

/-! S7 [339,340]. Extract a packed suffix digit by one division by a
power of two. The kernel equivalence also holds for words past the array. -/
namespace LegendreP2.Proofs.G27.RosserPrice.PriceBook

def divisionSuffix (b : PriceBook) (n j : ℕ) : ℕ :=
  (((b.words n)[j/16]?.getD 0) / 2^(208*(j%16))) % 2^208

def divisionHeight (b : PriceBook) (n j : ℕ) : ℕ :=
  b.divisionSuffix n j - b.divisionSuffix n (j+1)

theorem divisionSuffix_eq (b : PriceBook) (n j : ℕ) : b.divisionSuffix n j = b.suffix n j := by
  simp only [divisionSuffix, suffix, Nat.shiftRight_eq_div_pow]

theorem divisionHeight_eq (b : PriceBook) (n j : ℕ) : b.divisionHeight n j = b.height n j := by
  simp only [divisionHeight, height, divisionSuffix_eq]

def DivisionCell (b : PriceBook) (n j : ℕ) : Prop :=
  let g := b.grid
  b.divisionSuffix n (j+1) ≤ b.divisionSuffix n j ∧
    (n = 1 → g ≤ j → 3*100027*g*2^180 ≤ (b.divisionHeight 1 j+2^180)*100000*j) ∧
    (2 ≤ n → (if Odd n then 3*g else 2*g) ≤ j →
      27*j*b.divisionHeight (n-1) (j-g) + 100027*b.divisionSuffix (n-1) (j-g) ≤
        100000*j*b.divisionHeight n j) ∧
    (2 ≤ n → Odd n → g ≤ j → j < 3*g →
      3*100027*g*b.divisionHeight n (3*g) ≤ 100000*j*b.divisionHeight n j)

instance (b : PriceBook) (n j : ℕ) : Decidable (b.DivisionCell n j) := by
  unfold DivisionCell
  infer_instance

def divisionBlock (b : PriceBook) (n start width : ℕ) : Bool :=
  (List.range width).all fun k => decide (b.DivisionCell n (start+k))

theorem block_of_division {b : PriceBook} {n start width : ℕ}
    (h : b.divisionBlock n start width = true) : b.blockOK n start width = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hr : b.DivisionCell n (start+k) := of_decide_eq_true (List.all_eq_true.mp h k hk)
  apply decide_eq_true
  simpa only [DivisionCell, Cell, divisionSuffix_eq, divisionHeight_eq] using hr

end LegendreP2.Proofs.G27.RosserPrice.PriceBook
