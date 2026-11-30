import LegendreP2.Skeleton.SieveWeight

/-! S1 KERNELS and SINGLETON, S5 LEDGER_S5, S7 JOINT_PROOF, S8 SMOOTH_PROOF.
All polynomials include the divisor 1. lcm coefficients retain signs until a
complete remainder candidate has been formed. -/
noncomputable section
open Finset MeasureTheory
namespace LegendreP2.Skeleton

def gramSupport (R C : ℝ) : Finset ℕ :=
  (Finset.range ⌈R⌉₊).filter fun d =>
    0 < d ∧ Squarefree d ∧ ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < C
def gram (S : Finset ℕ) : ℝ := ∑ d ∈ S, (Nat.totient d : ℝ)⁻¹
def selbergCoeff (S : Finset ℕ) (d : ℕ) : ℝ :=
  d * ∑ j ∈ S.filter (d ∣ ·),
    (ArithmeticFunction.moebius (j/d) : ℝ) * ArithmeticFunction.moebius j /
      (gram S * Nat.totient j)
def divisorPoly (S : Finset ℕ) (w : ℕ → ℝ) (b : ℕ) :=
  ∑ d ∈ S.filter (· ∣ b), w d
def lcmCoeff (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => Nat.lcm i j = m), w i * w j
def lcmSupport (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ S).image fun ij => Nat.lcm ij.1 ij.2
def divClosed (S : Finset ℕ) : Prop :=
  1 ∈ S ∧ (∀ d ∈ S, 0 < d ∧ Squarefree d) ∧ ∀ d ∈ S, ∀ e, e ∣ d → e ∈ S
def gramForm (S : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, ∑ e ∈ S, f d * g e / Nat.lcm d e

/-- S1 KERNELS §Selberg, V3 R3_AUDIT. Dependencies: divisor inversion and
Mathlib Selberg quadratic-form diagonalization. 1000–2800 lines, high. -/
theorem optimal_square (S : Finset ℕ) (hS : divClosed S) :
    selbergCoeff S 1 = 1 ∧ (∀ d ∈ S, |selbergCoeff S d| ≤ 1) ∧
    gramForm S (selbergCoeff S) (selbergCoeff S) = 1/gram S ∧
    (∀ f : ℕ → ℝ, f 1 = 0 → gramForm S (selbergCoeff S) f = 0) := by
  sorry

/-- S1 SINGLETON (1); S includes every squarefree d<R when C=R.
Dependencies: finite totient/Möbius tables, harmonic integral, Euler tails.
1400–3300 lines, high. -/
theorem full_gram (R : ℝ) (h : 1 ≤ R) :
    let G := gram (gramSupport R R)
    Real.log R ≤ G ∧ G ≤ Real.log R + 1.48 ∧
      Real.log R + 1.332 - 12 * R ^ (-(1/3 : ℝ)) ≤ G := by
  sorry

/-- S8 SMOOTH_PROOF §分母, S9 PROOF §5. Dependencies: squarefree decomposition
by a forbidden prime, union bound (arbitrary radius, including R>C²).
380–950 lines, medium. -/
theorem restricted_gram (R C : ℝ) (hc : 1 < C) (hr : C ≤ R) :
    gram (gramSupport R R) -
      (∑ p ∈ (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ)),
        gram (gramSupport (R/p) (R/p)) / (p-1 : ℝ)) ≤ gram (gramSupport R C) := by
  sorry

/-- S1 WEIGHTS §4, S5 ASSEMBLY §2. Dependencies: mutual exclusion of sifted
and singleton events, λ₁=1 from optimal_square. Includes all residual pairs,
whether or not p is supported. 650–1500 lines, high. -/
theorem joint_singleton (k : Greaves) (hk : k.Valid) (q b : ℕ) (hb : 0 < b)
    (hq : q.Prime ∧ k.z ≤ q ∧ (q : ℝ) < k.y)
    (R C K : ℝ) (hr : 1 < R) (hc : 0 < C ∧ C ≤ k.cut q)
    (hK : k.W - k.w q ≤ K) :
    let S := gramSupport R C
    let w := selbergCoeff S
    markCharge k q b ≤ K * (divisorPoly S w b)^2 +
      ∑ p ∈ primeBand b k.z (k.cut q),
        max 0 (k.w p - K * (1 + (if p ∈ S then w p else 0))^2) * siftIndicator (b/p) q := by
  sorry

/-- S5 LEDGER_S5 §1, S7 JOINT_PROOF §I. Dependencies: finite lcm fibers.
100–260 lines, low. -/
theorem lcm_group (S : Finset ℕ) (w F : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * F (Nat.lcm i j)) =
    ∑ m ∈ lcmSupport S, lcmCoeff S w m * F m := by
  sorry

/-- S5 LEDGER_S5, gcd split and Möbius separation. Dependencies: gcd
factorization, divisor sum of μ, finite reindexing. 700–1800 lines, high. -/
theorem gcd_separate (S : Finset ℕ) (M : ℕ) (hb : S ⊆ Finset.Icc 1 M) (w F : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * F (Nat.lcm i j)) =
    ∑ g ∈ Finset.Icc 1 M, ∑ e ∈ Finset.Icc 1 M,
    ∑ a ∈ (Finset.Icc 1 M).filter (fun a => g*e*a ∈ S),
    ∑ b ∈ (Finset.Icc 1 M).filter (fun b => g*e*b ∈ S),
      (ArithmeticFunction.moebius e : ℝ) * w (g*e*a) * w (g*e*b) * F (g*e^2*a*b) := by
  sorry

def classWeight (j k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (1 + (p : ℝ)^(j+1))/(p-1)
def sharedDiscount (j p : ℕ) : ℝ :=
  (1 + ((p:ℝ)-2)*p^(j+1)) / (1+(p:ℝ)^(j+1))^2

/-- S5 AUDIT_LCM_S5 §§矩的对象、Euler 积的方向. Dependencies: ternary
assignment to two squarefree factors, polyharmonic/Rankin majorants for
9^ω. This L² estimate permits either Cauchy axis to carry the lcm coefficient.
800–2000 lines, high. -/
theorem lcm_box_L2 (S : Finset ℕ) (hS : divClosed S) (R w : ℝ) (j : ℕ)
    (hR : 1 < R) (hsize : ∀ i ∈ S, (i:ℝ) < R) (hw : 0 ≤ w)
    (hamp : ∀ i ∈ S, R/2^(j+1) < (i:ℝ) → |selbergCoeff S i| ≤ w) :
    let X := R^2 / 2^j
    let y := 2*Real.log R
    let s := 1+8/y
    let poly := ∑ k ∈ Finset.range 9, (Nat.choose 8 k : ℝ)*y^k / k.factorial
    let rankin := Real.exp 8*(1+y/8)^8 * ∏ p ∈ (Finset.range 98).filter Nat.Prime,
      (1+8*(p:ℝ)^(-s)) * (1-(p:ℝ)^(-s))^8
    (∑ m ∈ (lcmSupport S).filter (fun m : ℕ => X/2 < (m:ℝ) ∧ (m:ℝ) ≤ X),
      (lcmCoeff S (selbergCoeff S) m)^2) ≤ X*w^4*min poly rankin := by
  sorry

/-- S7 JOINT_PROOF (1), S8 SMOOTH_PROOF §按最小公倍数的一阶矩.
Dependencies: optimal_square, lcm_group, local divisor polynomials.
1200–3100 lines, high. -/
theorem signed_moments (S : Finset ℕ) (hS : divClosed S) (j : ℕ) (hj : j ≤ 1) :
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ)^j * |lcmCoeff S (selbergCoeff S) m|) ≤
      ∑ u ∈ S, ∑ v ∈ S, classWeight j u * classWeight j v *
        ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p := by
  sorry

/-- Trapezoid average of the signed discrepancy for the lattice m/d + θ.
At δ=0 this is the original hard-window difference. -/
def latticeError (x h d θ δ : ℝ) : ℝ :=
  let ψ := fun t : ℝ => Int.fract t - 1/2
  if δ = 0 then ψ (x/d+θ) - ψ ((x+h)/d+θ) else
  (∫ s in (0:ℝ)..δ*h, ψ ((x+s)/d+θ) - ψ ((x+s+(1-δ)*h)/d+θ)) / (δ*h)

/-- S8 SMOOTH_PROOF §格点误差. Dependencies: periodic primitive of fract−1/2
of oscillation 1/8, two endpoint differences. 350–1000 lines, medium. -/
theorem lattice_smooth (x h d θ δ : ℝ) (hh : 0 < h) (hd : 0 < d)
    (hδ : 0 < δ ∧ δ ≤ 1/2) :
    |latticeError x h d θ δ| ≤ min 1 (d/(4*δ*h)) := by
  sorry

/-- Left or right value of the combined sawtooth at an integer knot. -/
def phaseEdge (M : ℕ) (a : ℕ → ℝ) (i : ℕ) (left : Bool) : ℝ :=
  ∑ d ∈ M.divisors, a d * (Int.fract ((i:ℝ)/d) - 1/2 +
    (if left = true ∧ d ∣ i then 1 else 0))
def phasePrimitive (M : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ d ∈ M.divisors, a d * d * ((Int.fract (t/d))^2 - Int.fract (t/d))/2
/-- The primitive is quadratic between successive integers. Its only possible
interior extremum is at the zero of the combined sawtooth on that cell. -/
def phaseTest (M : ℕ) (a : ℕ → ℝ) (i : ℕ) (interior : Bool) : ℝ :=
  if interior then (i:ℝ) + min 1 (max 0 (-phaseEdge M a i false /
      (∑ d ∈ M.divisors, a d / d))) else i

/-- S8 PHASE8 §2, hard oscillation and translated primitive. Dependencies:
same periodic primitive as lattice_smooth, finite knot extrema for the
signed local divisor polynomial. Check both one-sided limits. 650–1650 lines,
high. q absorbs the fixed exterior factors and the nonwheel part of the lcm. -/
theorem phase_block (M : ℕ) (a : ℕ → ℝ) (K₀ K₁ x h q δ : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hh : 0 < h) (hd : 0 ≤ δ ∧ δ ≤ 1/2)
    (hedges : ∀ i ≤ M, ∀ j ≤ M, ∀ b c : Bool,
      |phaseEdge M a i b - phaseEdge M a j c| ≤ K₀)
    (hcrit : ∀ i ≤ M, ∀ j ≤ M, ∀ b c : Bool,
      |phasePrimitive M a (phaseTest M a i b) -
        phasePrimitive M a (phaseTest M a j c)| ≤ K₁) :
    |∑ d ∈ M.divisors, a d * latticeError x h (q*d) 0 δ| ≤
      if δ = 0 then K₀ else min K₀ (2*K₁*q/(δ*h)) := by
  sorry

/-- S5 MAIN_S5 odd-lattice identity and S8 SMOOTH_PROOF first section.
Dependencies: floors for a strict left endpoint and a closed right endpoint,
integration of the finite shift indicator. 240–650 lines, medium. -/
theorem residue_mass (n d r : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 < d) (hr : r < d)
    (hδ : 0 ≤ δ ∧ δ ≤ 1/2) :
    weightedTotal n δ (fun m => if m % d = r then 1 else 0) =
      (1-δ)*(2*n)/d + latticeError ((n:ℝ)^2) (2*n) d (-(r:ℝ)/d) δ := by
  sorry

/-- S1 WEIGHTS §3 (6),(6a), S8 CERT_S8 curvature amendment.
Dependencies: minimum-prime correction, h/p²+1, injectivity on the large
square quotient, decreasing integral. Charges apply before normalization.
800–1900 lines, high. -/
theorem bad_square_bound (n : ℕ) (δ : ℝ) (k : Greaves) (hk : k.Valid)
    (hn : 0 < n) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) (hz : Real.exp 1 ≤ k.z-1)
    (hcut : k.z ≤ ((n:ℝ)^2) ^ (1/3:ℝ)) :
    let x := (n:ℝ)^2
    let tail := k.W * (1 + 1/(n:ℝ)) * x ^ (-(1/6:ℝ))
    let t := Real.log (k.z-1)
    badTotal n δ k ≤ 2*(n:ℝ) * (tail +
      min (k.W/(k.z-1)) (9*k.curve*(k.U-1/3)/(Real.log k.D)^2 *
        (t^2 + 2*t + 2)/(k.z-1))) := by
  sorry

structure SelbergAPI : Prop where
  optimal : type_of% optimal_square
  full : type_of% full_gram
  restricted : type_of% restricted_gram
  singleton : type_of% joint_singleton
  lcm : type_of% lcm_group
  gcd : type_of% gcd_separate
  boxL2 : type_of% lcm_box_L2
  moments : type_of% signed_moments
  smooth : type_of% lattice_smooth
  phase : type_of% phase_block
  residue : type_of% residue_mass
  bad : type_of% bad_square_bound
theorem selbergAPI : SelbergAPI :=
  ⟨optimal_square, full_gram, restricted_gram, joint_singleton,
    lcm_group, gcd_separate, lcm_box_L2, signed_moments, lattice_smooth, phase_block, residue_mass,
    bad_square_bound⟩

end LegendreP2.Skeleton
