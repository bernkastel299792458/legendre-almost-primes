import LegendreP2.Statement

/-! Replay primitives for directed real bounds. Blueprint §2 C0–C2 and
L0b/INPUTS.md §3. Certificates use inclusive rational endpoints. Producers
can round outward after each operation. The Taylor order and range-reduction
factor are data, so different blocks can use different precision. -/
namespace LegendreP2.Skeleton

structure RatBox where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def RatBox.Holds (b : RatBox) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)
def RatBox.fits (small large : RatBox) : Bool :=
  decide (large.lo ≤ small.lo ∧ small.hi ≤ large.hi)
def RatBox.mul (a b : RatBox) : RatBox :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def expLowerSum (t : ℚ) (terms : ℕ) : ℚ :=
  ∑ j ∈ Finset.range terms, t^j / (j.factorial : ℚ)

/-- N1 · Blueprint C1, F4/Interval/Exp. Nonnegative exponential series.
Independent; 30–90 lines, low. -/
theorem expLowerSum_sound (t : ℚ) (terms : ℕ) (ht : 0 ≤ t) :
    (expLowerSum t terms : ℝ) ≤ Real.exp (t : ℝ) := by sorry

def expBox (q : ℚ) (pieces terms : ℕ) : RatBox :=
  let u := |q| / (pieces : ℚ)
  let s := expLowerSum u terms
  let hi := (s + 2 * u^terms / (terms.factorial : ℚ))^pieces
  let lo := s^pieces
  if 0 ≤ q then ⟨lo,hi⟩ else ⟨1/hi,1/lo⟩

def expOK (q : ℚ) (pieces terms : ℕ) : Bool :=
  decide (0 < pieces ∧ 0 < terms ∧ |q| ≤ (pieces : ℚ))

/-- N2 · Blueprint C1, F4/Interval/Exp: after reduction u ≤ 1 the ratios
after term m are ≤ 1/2 for m ≥ 1. Depends on N1. 100–250 lines, medium. -/
theorem expBox_sound (q : ℚ) (k m : ℕ) (h : expOK q k m = true) :
    (expBox q k m).Holds (Real.exp q) := by sorry

inductive CalcOp
  | add | neg | mul | inv | exp (pieces terms : ℕ) | log (pieces terms : ℕ)
  deriving Repr, DecidableEq

noncomputable def CalcOp.eval (op : CalcOp) (x y : ℝ) : ℝ :=
  match op with
  | .add => x+y
  | .neg => -x
  | .mul => x*y
  | .inv => x⁻¹
  | .exp .. => Real.exp x
  | .log .. => Real.log x

/-- One check at a node of an arithmetic trace. For log, exponentiate
the proposed *output* endpoints to verify the two inequalities. -/
def checkOp (op : CalcOp) (a b out : RatBox) : Bool :=
  match op with
  | .add => (RatBox.mk (a.lo+b.lo) (a.hi+b.hi)).fits out
  | .neg => (RatBox.mk (-a.hi) (-a.lo)).fits out
  | .mul => (a.mul b).fits out
  | .inv => decide (0 < a.lo ∨ a.hi < 0) && (RatBox.mk (1/a.hi) (1/a.lo)).fits out
  | .exp k m => expOK a.lo k m && expOK a.hi k m &&
      (RatBox.mk (expBox a.lo k m).lo (expBox a.hi k m).hi).fits out
  | .log k m => expOK out.lo k m && expOK out.hi k m &&
      decide ((expBox out.lo k m).hi ≤ a.lo ∧ a.hi ≤ (expBox out.hi k m).lo)

/-- N3 · Blueprint C0–C1, F4/Interval/{Basic,Exp,Log}. Depends on N2 and
ordered-field arithmetic. 180–400 lines, medium. -/
theorem checkOp_sound (op : CalcOp) (a b out : RatBox) (x y : ℝ)
    (hx : a.Holds x) (hy : b.Holds y) (hc : checkOp op a b out = true) :
    out.Holds (op.eval x y) := by sorry

/-- Pairs certify the integer and a proper divisor; candidates labelled
prime undergo a kernel primality test. A block enumerates every index. -/
def primeBitOK (n : ℕ) (declared : Bool) (d : ℕ) : Bool :=
  if declared then decide n.Prime else decide (n < 2 ∨ (1 < d ∧ d < n ∧ d ∣ n))

/-- N4 · L0b/check_inputs.py segmented sieve; Blueprint C2. Independent.
Use Nat.Prime or an interchangeable verified primality checker. 20–60 lines, low. -/
theorem primeBitOK_sound (n d : ℕ) (b : Bool) (h : primeBitOK n b d = true) :
    n.Prime ↔ b = true := by sorry

end LegendreP2.Skeleton
