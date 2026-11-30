import LegendreP2.Skeleton.Core

/-! S8/FINITE8.md §有限上筛的原问题与对偶, S7/extension_wheel.py.
Rational primal weights and all factor masks suffice for an upper bound.
The generator may optimize however it likes. -/
namespace LegendreP2.Skeleton

def wheelCount (W start width : ℕ) : ℕ :=
  ((Finset.range width).filter fun i => (start+i).Coprime W).card

structure WheelTerm where
  support : Finset ℕ
  coeff : ℚ
  lower : ℕ
  upper : ℕ
  deriving DecidableEq

def WheelTerm.divisor (t : WheelTerm) : ℕ := ∏ p ∈ t.support, p

structure WheelLP where
  W : ℕ
  width : ℕ
  extra : Finset ℕ
  terms : List WheelTerm

def WheelLP.maskPrice (r : WheelLP) (mask : Finset ℕ) : ℚ :=
  (r.terms.map fun t => if t.support ⊆ mask then t.coeff else 0).sum

def WheelLP.primalOK (r : WheelLP) : Bool :=
  decide (0 < r.W ∧ (∀ p ∈ r.extra, Nat.Prime p ∧ Nat.Coprime p r.W)) &&
  r.terms.all (fun t => decide (t.support ⊆ r.extra)) &&
  decide (∀ s ∈ r.extra.powerset, (if s = ∅ then 1 else 0 : ℚ) ≤ r.maskPrice s)

def WheelLP.boundsOK (r : WheelLP) : Bool :=
  r.terms.all fun t =>
    let d := t.divisor
    decide (0 < d ∧ ∀ j ∈ Finset.range r.W,
      t.lower ≤ wheelCount r.W j (r.width/d) ∧
      wheelCount r.W j ((r.width+d-1)/d) ≤ t.upper)

def WheelLP.cap (r : WheelLP) : ℚ :=
  (r.terms.map fun t => t.coeff * ((if 0 ≤ t.coeff then t.upper else t.lower : ℕ) : ℚ)).sum

/-- F1a · S8/FINITE8.md, primal mask constraints. No optimality or LP
solver assumption. Depends on finite prime factorization and divisor masks.
180–420 lines, medium. -/
theorem wheelMask_bound (r : WheelLP) (h : r.primalOK = true) (m : ℕ) :
    (if m.Coprime (∏ p ∈ r.extra, p) then 1 else 0 : ℚ) ≤
      (r.terms.map fun t => if t.divisor ∣ m then t.coeff else 0).sum := by sorry

/-- F1b · S8/FINITE8.md, cW of floor/ceil block lengths. Depends on F1a
and periodicity of the coprimality indicator. Signed weights use opposite
endpoints. The floor is safe because the survivor count is integral.
280–750 lines, medium. -/
theorem wheelLP_bound (hm : type_of% wheelMask_bound) (r : WheelLP)
    (h : r.primalOK = true) (hb : r.boundsOK = true) (start : ℕ) :
    wheelCount (r.W * ∏ p ∈ r.extra, p) start r.width ≤ ⌊r.cap⌋₊ := by sorry

structure WheelAPI : Prop where
  blockBound : ∀ (r : WheelLP), r.primalOK = true → r.boundsOK = true →
    ∀ start : ℕ, wheelCount (r.W * ∏ p ∈ r.extra, p) start r.width ≤ ⌊r.cap⌋₊

theorem wheelAPI : WheelAPI := ⟨wheelLP_bound wheelMask_bound⟩

end LegendreP2.Skeleton
