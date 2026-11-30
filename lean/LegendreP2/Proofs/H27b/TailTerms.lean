import LegendreP2.Proofs.H27b.TailMonotone
import LegendreP2.Proofs.G27.S5Columns
import LegendreP2.Interval.Expr

/-! S5, ASSEMBLY §4 and certificate_s5.py, positive_b_bound. The small
odd-divisor tail and five prime-inner shell fees have different exponent
gaps. Build them from the original rational grid, axis, and cutoff. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Interval LegendreP2.Proofs.G27
local instance : Add Expr := ⟨Expr.add⟩
local instance : Sub Expr := ⟨Expr.sub⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Div Expr := ⟨Expr.div⟩
local instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩

def parameter (_ : ℕ) : ℝ := 0

noncomputable def val (e : Expr) : ℝ := e.denote parameter

structure Term where
  C : Expr
  r : Expr
  h : ℚ
  a : Expr
  b : Expr
  u : Expr
  v : Expr
  gap : ℚ

noncomputable def Term.value (t : Term) (L : ℝ) : ℝ :=
  shellRay (val t.C) (val t.r) t.h (val t.a) (val t.b) (val t.u) (val t.v) t.gap L

/-- q^(j/4) for the six spatial exponents which occur in the Fourier proof. -/
def fourthPow (q : Expr) : ℕ → Expr
  | 0 => 1
  | 1 => .sqrt (.sqrt q)
  | 2 => .sqrt q
  | 3 => .sqrt q * .sqrt (.sqrt q)
  | 4 => q
  | 6 => q * .sqrt q
  | n => .ipow (.sqrt (.sqrt q)) n

def tau : ℚ := 267/500
def density (t₀ : ℚ) : ℚ :=
  let ell := 950*t₀-7/10
  1/(2*ell)+(42/100)/ell^3

def numbers (c : S5Cell) (amplitude kap : ℚ) : List Term :=
  let t₀ := tau*c.lo
  let t₁ := tau*c.hi
  let σ := c.level-t₁
  let density := Expr.lit (density t₀)
  let eta := Expr.lit (33/128)
  let w := Expr.lit ((51/100)/(314/100)+1/2)
  let slope := Expr.lit (kap/(314/100))
  let pn := Expr.lit 9
  let ps := Expr.lit (1+kap)
  let fixed (coef : Expr) (pd pq : ℕ) (phase : ℚ) (phaseCoef : Expr)
      (extra : ℚ) (a b u v : Expr) : Term :=
    let z := 1/fourthPow 2 pq
    let C := .lit (tau*amplitude) * coef * phaseCoef * fourthPow (.lit (10331/100000)) pd /
      (1-z) / (1-1/fourthPow 2 pd)
    ⟨C, z, pq/4*(t₁-t₀), a, b, u, v,
      1/2-pq/4*t₁-pd/4*σ-phase+extra⟩
  [⟨.lit (128*tau*amplitude)*density, 0, 0, 1, 0, 1, 0, 1/2-t₁⟩,
   fixed (eta*density/2) 4 4 0 1 kap 1 0 1 0,
   fixed (.sqrt (eta*eta*density)) 4 2 0 1 0 w slope 1 0,
   fixed (density*.sqrt eta) 2 4 0 1 0 w slope pn ps,
   fixed (.sqrt (eta*density)) 6 6 (-1/2) 1 0 w slope 0 1,
   fixed (8*.sqrt eta*density) 1 3 (1/4) 1 (-kap/4) w slope 1 0]

def amplitude (marked : Bool) (c : S5Cell) : ℚ :=
  let r := s5Row 8
  if marked then min (c.hi-r.V) (min (9*(r.U-1/3)*c.hi^2) (r.U-r.V))
  else r.U-r.V

def terms (marked : Bool) (c : S5Cell) : List Term :=
  match c.method with
  | .bilinear false kap => numbers c (amplitude marked c) kap
  | _ => []

noncomputable def charge (marked : Bool) (c : S5Cell) (L : ℝ) : ℝ :=
  ((terms marked c).map (fun t => t.value L)).sum

def inputsOK (c : S5Cell) : Bool :=
  match c.method with
  | .bilinear false kap => decide (65 ≤ 950*kap ∧ 24 ≤ 950*tau*c.lo ∧
      0 < c.lo ∧ c.lo < c.hi ∧ c.hi*tau < c.level)
  | _ => false

def gapsOK (c : S5Cell) := inputsOK c &&
  (terms false c).all fun j => decide (0 ≤ j.h ∧ 4 ≤ 950*j.gap)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem allGaps : ((s5Grid 8).deduct ++ (s5Grid 8).marked).all gapsOK = true := by decide +kernel

end LegendreP2.Proofs.H27b.Tail
