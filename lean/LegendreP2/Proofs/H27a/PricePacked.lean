import LegendreP2.Proofs.H27a.PriceInteger

/-! S8 §3, S7 §4. Read eight affine certificates from one natural word.
The balanced search tree locates a word without reducing a full array.
Only the decoded pieces enter the mathematical price verification. -/
namespace LegendreP2.Proofs.H27a.Price

inductive Words where
  | leaf (word : ℕ)
  | fork (pivot : ℕ) (left right : Words)

def Words.atIndex (i : ℕ) : Words → ℕ
  | .leaf w => w
  | .fork pivot a b => if i < pivot then a.atIndex i else b.atIndex i

def decode (w : Words) (size j : ℕ) : Piece :=
  if j < size then
    let a := w.atIndex (j/8) / 2^(192*(j%8))
    ⟨a%2^56,(a/2^56)%2^56,(a/2^112)%2^80⟩
  else default

def integerBlock (t : Table) (n start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => integerCell t n (start+k) && integerBlock t n start k

theorem integerBlock_sound (t : Table) (n start len : ℕ) (ok : integerBlock t n start len = true)
    (j : ℕ) (hj : j < len) : CellOK t n (start+j) := by
  induction len with
  | zero => omega
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
    by_cases he : j=k
    · exact he ▸ integerCell_sound t n (start+k) h₁
    · exact ih h₂ (by omega)

end LegendreP2.Proofs.H27a.Price
