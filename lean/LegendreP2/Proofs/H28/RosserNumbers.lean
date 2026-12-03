import Mathlib

/-! S7 ?4. Integer mesh, prefix sums and cell checks for the Rosser front. -/
namespace LegendreP2.Proofs.H28.RosserTable

abbrev g : ℕ := 4096
abbrev W : ℕ := 270336
abbrev scale : ℕ := 10000000000000
abbrev count : ℕ := 41232

def idx (j : ℕ) : ℕ :=
  if j < 36864 then j else if j < 61440 then 36864+(j-36864)/8
  else if j < 102400 then 39936+(j-61440)/64
  else if j < W then 40576+(j-102400)/256 else count

def edge (i : ℕ) : ℕ :=
  if i < 36864 then i else if i < 39936 then 36864+8*(i-36864)
  else if i < 40576 then 61440+64*(i-39936)
  else if i < count then 102400+256*(i-40576) else W

abbrev Data := Bool → ℕ → ℕ

def val (v : Data) (p : Bool) (j : ℕ) : ℕ := v p (idx j)
def tail (v t : Data) (p : Bool) (j : ℕ) : ℕ :=
  t p (idx j + 1) + (edge (idx j+1)-j) * val v p j
def DirectOK (v t : Data) (p : Bool) (i : ℕ) : Prop :=
  let j := edge i
  27*j*val v (!p) (j-g) + 100027*tail v t (!p) (j-g) ≤ 100000*j*v p i

def SegmentOK (v t : Data) (i : ℕ) : Prop :=
  (∀ p, v p (i+1) ≤ v p i ∧
    t p (i+1)+(edge (i+1)-edge i)*v p i = t p i) ∧
  (2*g ≤ edge i → DirectOK v t false i) ∧ (3*g ≤ edge i → DirectOK v t true i) ∧
  (g ≤ edge i → edge i < 3*g →
    3*100027*g*(scale+val v true (3*g)) ≤ 100000*edge i*(scale+v true i))

instance (v t : Data) (i : ℕ) : Decidable (SegmentOK v t i) := by
  unfold SegmentOK DirectOK
  infer_instance

end LegendreP2.Proofs.H28.RosserTable
