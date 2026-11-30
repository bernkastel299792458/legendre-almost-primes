import LegendreP2.Skeleton.BandsLedger
import LegendreP2.Skeleton.Sieve

/-! V5 BILINEAR_AUDIT §§1–3, V6 certificate_audit §§1–3 and S8 CERT_S8
§§1–3. Only the signed primary polynomial is passed to a whole-block Fourier
estimate. Residual singleton and pair costs stay in the per-prime upper bound. -/
open Finset
namespace LegendreP2.Skeleton

/-- A mixed square may send just its large-space diagonal to Fourier.
The share is the multiplier of the *squared* polynomial, already squared
when obtained from the interpolation parameter. -/
inductive OuterKernel
  | pointwise
  | square (radius sieveCut share : ℚ)
  | oddTree (level sieveCut : ℚ) (firstTruePrime : ℕ)
  deriving DecidableEq, Repr

def OuterKernel.matches (model : OuterKernel) (kind : OuterMethod) : Bool :=
  match model, kind with
  | .pointwise, .wheel | .pointwise, .phaseSquare | .pointwise, .absoluteSquare
  | .pointwise, .mixedSquare | .pointwise, .rosser => true
  | .square r c s, .fourierSquare => decide (0 < c ∧ c ≤ r ∧ 0 < s ∧ s ≤ 1)
  | .oddTree y c p, .fourierRosser => decide (0 < c ∧ 0 < y ∧ 3 ≤ p)
  | _, _ => false

noncomputable def OuterKernel.remainderAt (model : OuterKernel) (r : BandRow) (n q : ℕ) : ℝ :=
  let k := r.kernel n
  let x := (n : ℝ)^2
  let h := (2 : ℝ)*n
  let w := k.W - k.w q
  match model with
  | .pointwise => 0
  | .square rad cut share =>
    let support := gramSupport (r.cut n rad) (r.cut n cut)
    w * share * ∑ m ∈ lcmSupport support, lcmCoeff support (selbergCoeff support) m *
      latticeError x h ((q:ℝ)*m) 0 r.delta
  | .oddTree lev cut B =>
    let z := r.cut n cut
    let Y := r.cut n lev
    let c := Real.log B * oddEuler B
    w * tagMean c B z (fun t =>
      ∑ S ∈ (oddPrimes z).powerset, subsetCoeff .upper t Y S *
        latticeError x h (2*q*(∏ p ∈ S, (p:ℝ))) (1/2) r.delta)

/-- Each prime in the fine cell is paid up to its own signed discrepancy. -/
def OuterKernel.paysStep (model : OuterKernel) (r : BandRow) (n : ℕ) (s : AbelStep) : Prop :=
  ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q : ℝ) →
    outerCharge r n q ≤ r.unitMass n * s.height / q + model.remainderAt r n q

def OuterKernel.paysOscillation (model : OuterKernel) (r : BandRow) (n : ℕ)
    (b : OuterBlock) : Prop :=
  (∑ q ∈ (LegendreInputs.primesLT (r.cut n b.hi)).filter (fun q : ℕ => r.cut n b.lo ≤ (q:ℝ)),
    model.remainderAt r n q) ≤ r.unitMass n * b.oscillation

/-- T1b · S5 ASSEMBLY §§1–2, S8 CERT_S8 §3. Dependencies: partition of
strict prime prefixes, sums of per-prime upper bounds and the *same*
signed sum at whole-block scope. 160–350 lines, medium. -/
theorem block_of_signed (r : BandRow) (n : ℕ) (b : OuterBlock) (model : OuterKernel)
    (hbase : 1 < (r.kernel n).D) (hf : stepsFit b.lo b.steps b.hi = true)
    (hpay : ∀ s ∈ b.steps, model.paysStep r n s) (hosc : model.paysOscillation r n b) :
    b.Sound r n := by sorry

end LegendreP2.Skeleton
