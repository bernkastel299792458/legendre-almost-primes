import LegendreP2.Proofs.H27b.FiniteScaling
import LegendreP2.Interval.Expr

/-! S5 ASSEMBLY §§2,4. Generalize G27's finite Fourier envelope from
[339,340] to arbitrary positive logarithmic slab endpoints. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.FiniteSlab
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

open LegendreP2.Interval

namespace Cert
local instance : Add Expr := ⟨Expr.add⟩
local instance : Sub Expr := ⟨Expr.sub⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Div Expr := ⟨Expr.div⟩
local instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩

private noncomputable def val (e : Expr) := e.denote (fun _ => 0)

private def squareSteps (e : Expr) : ℕ → Expr
  | 0 => e
  | k+1 => .ipow (squareSteps e k) 2

private def smallExp (q : ℚ) : Expr := squareSteps (.exp (.lit (q/256))) 8
private def endpointExp (left right q : ℚ) := smallExp (max (left*q) (right*q))

private theorem squareSteps_eq (e : Expr) (k : ℕ) :
    val (squareSteps e k) = (val e)^(2^k : ℕ) := by
  induction k with
  | zero => simp [squareSteps]
  | succ k ih =>
    change val (squareSteps e k) ^ (2:ℤ) = _
    rw [show (2:ℤ) = (2:ℕ) by rfl, zpow_natCast, ih, ← pow_mul, pow_succ]

private theorem smallExp_eq (q : ℚ) : val (smallExp q) = Real.exp (q:ℝ) := by
  rw [smallExp, squareSteps_eq]
  change Real.exp (((q/256:ℚ):ℝ)) ^ (256:ℕ) = _
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem endpointExp_eq (left right q : ℚ) : val (endpointExp left right q) = endExp (left:ℝ) (right:ℝ) (q:ℝ) := by
  rw [endpointExp,smallExp_eq]
  simp [endExp]

private def geomPrefix (q : Expr) : ℕ → Expr
  | 0 => 0
  | n+1 => geomPrefix q n + .ipow q (.ofNat n)

private theorem prefix_eq (q : Expr) (n : ℕ) :
    val (geomPrefix q n) = ∑ j ∈ range n, (val q)^j := by
  induction n with
  | zero =>
    change ((0:ℚ):ℝ) = _
    simp
  | succ n h =>
    change val (geomPrefix q n) + (val q)^((n:ℕ):ℤ) = _
    rw [sum_range_succ,h,zpow_natCast]

private def geomExpr (left right t sigma d p phase : ℚ) (n : ℕ) : Expr :=
  geomPrefix (.pow 2 (.lit (-p))) n * .pow (.lit (10331/100000)) (.lit d) *
    endpointExp left right (d*sigma+p*t+phase-1/2) / (1-.pow 2 (.lit (-d)))

private theorem geo_eq (left right t sigma d p phase : ℚ) (n : ℕ) :
    val (geomExpr left right t sigma d p phase n) = geo left right t sigma d p phase n := by
  change val (geomPrefix _ n) * _ * val (endpointExp _ _ _) / _ = _
  rw [prefix_eq,endpointExp_eq]
  unfold geo
  change (∑ j ∈ range n, (((2:ℚ):ℝ) ^ ((-p:ℚ):ℝ))^j) *
      (((10331/100000:ℚ):ℝ)^(d:ℝ)) * _ /
      (((1:ℚ):ℝ)-((2:ℚ):ℝ)^((-d:ℚ):ℝ)) = _
  push_cast <;> rfl

def chargeExpr (left right tau t sigma amplitude b tailRate : ℚ) (boxes K : ℕ) : Expr :=
  let π : Expr := .pi 8
  let a : Expr := .lit (33/128)
  let B : Expr := .lit b
  let m : ℚ := (K/2 : ℕ)
  let w := (1 + .log (.lit m))/π + .lit (m/(2*m+1))
  let P := 4 + 3/π*(.lit right + .log (.lit (34*(K:ℚ))))
  let L : Expr := .lit (1+right*t)
  let xmax := (1+2*smallExp (-left/2))/2
  let g := geomExpr left right t sigma
  .lit (tau*amplitude*(right/2)) * (
    .lit (128*tailRate)*endpointExp left right (t-1/2) +
    .lit ((33/128)*b/((K:ℚ)+1))*g 1 1 0 boxes +
    2 * .sqrt (a*a*B) * w * g 1 (1/2) 0 boxes +
    2*B * .sqrt (a*P) * w * g (1/2) 1 0 boxes +
    2 * .sqrt (a*B*L/π) * w * g (3/2) (3/2) (-1/2) boxes +
    8 * .pow (2/π) (.lit (1/4)) * .sqrt a * B * .pow xmax (.lit (1/4)) *
      .pow (.lit K) (.lit (1/4)) * w * g (1/4) (3/4) (1/4) boxes)

private theorem val_add (u v : Expr) : val (u+v) = val u + val v := rfl
private theorem val_mul (u v : Expr) : val (u*v) = val u * val v := rfl
private theorem val_div (u v : Expr) : val (u/v) = val u / val v := rfl
private theorem val_log (u : Expr) : val (.log u) = Real.log (val u) := rfl
private theorem val_sqrt (u : Expr) : val (.sqrt u) = Real.sqrt (val u) := rfl
private theorem val_pow (u v : Expr) : val (.pow u v) = val u ^ val v := rfl
private theorem val_lit (q : ℚ) : val (.lit q) = (q:ℝ) := rfl
private theorem val_pi (j : ℕ) : val (.pi j) = Real.pi := rfl
private theorem val_nat (n : ℕ) : val (OfNat.ofNat n) = (n:ℝ) := by
  change ((n:ℚ):ℝ) = (n:ℝ)
  simp

theorem chargeExpr_eq (left right tau t sigma amplitude b tailRate : ℚ) (boxes K : ℕ) :
    val (chargeExpr left right tau t sigma amplitude b tailRate boxes K) =
      charge left right tau t sigma amplitude b tailRate boxes K := by
  simp only [chargeExpr, charge, slabFlatCap, val_add, val_mul, val_div,
    val_log, val_sqrt, val_pow, val_lit, val_pi, val_nat 1, val_nat 2, val_nat 3,
    val_nat 4, val_nat 8, val_nat 340, geo_eq, smallExp_eq,
    endpointExp_eq, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] <;>
    push_cast <;> ring

def check (left right tau t sigma amplitude b tailRate : ℚ) (boxes K : ℕ) (cap : ℚ) :=
  Expr.checkLT 160 8 (fun _ => Box.point 0) (chargeExpr left right tau t sigma amplitude b tailRate boxes K) (.lit cap)

theorem sound {left right tau t sigma amplitude b tailRate cap : ℚ} {boxes K : ℕ}
    (h : check left right tau t sigma amplitude b tailRate boxes K cap = true) :
    charge left right tau t sigma amplitude b tailRate boxes K ≤ (cap : ℝ) := by
  rw [← chargeExpr_eq]
  exact (Expr.closedLT 160 8 _ (.lit cap) h).le

end Cert
end LegendreP2.Proofs.H27b.FiniteSlab
