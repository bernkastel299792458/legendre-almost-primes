import LegendreP2.Skeleton.Bands
import Mathlib.Data.Nat.Pairing

/-! S7 FOURIER_PROOF §§1,3. The hard-window Fourier charge on the
actual exterior prime block. The lcm layout takes absolute values of
the grouped coefficient. The ge² layout takes absolute values on the
original triple support, before any Möbius separation. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

/-- A hard-window phase with zero shift and its original real coefficients. -/
structure HardSignal (ι : Type*) where
  support : Finset ι
  weight : ι → ℝ
  modulus : ι → ℝ

def HardSignal.error {ι : Type*} (a : HardSignal ι) (x h : ℝ) : ℝ :=
  ∑ i ∈ a.support, a.weight i * latticeError x h (a.modulus i) 0 0

def HardSignal.dc {ι : Type*} (a : HardSignal ι) (K : ℕ) : ℝ :=
  (∑ i ∈ a.support, |a.weight i|) / (K + 1 : ℝ)

def HardSignal.transform {ι : Type*} (a : HardSignal ι) (w : ι → ℝ) (x : ℝ) (k : ℕ) : ℂ :=
  ∑ i ∈ a.support, (w i : ℂ) * fourierE (k * (x / a.modulus i))

def HardSignal.ac {ι : Type*} (a : HardSignal ι) (x h : ℝ) (K : ℕ) : ℝ :=
  let J := (K + 1 : ℝ)
  let aw := fun i => |a.weight i|
  ∑ k ∈ Icc 1 K,
    (vaalerW (k/J)/(Real.pi*k) * ‖a.transform a.weight x k - a.transform a.weight (x+h) k‖ +
      (1-k/J)/J * (‖a.transform aw x k‖ + ‖a.transform aw (x+h) k‖))

theorem HardSignal.original_bound {ι : Type*} (a : HardSignal ι) (e : ι ≃ ℕ)
    (f : FourierAPI) (x h : ℝ) (K : ℕ) (hk : 1 ≤ K) :
    |a.error x h| ≤ a.dc K + a.ac x h K := by
  have H := f.original (a.support.map e.toEmbedding) (fun i => a.weight (e.symm i))
    (fun i => x / a.modulus (e.symm i)) (fun i => (x+h) / a.modulus (e.symm i)) K hk
  simpa only [error, dc, ac, transform, latticeError, ite_true, add_zero, saw,
    sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using H

def blockPrimes (r : BandRow) (n : ℕ) (b : OuterBlock) : Finset ℕ :=
  (LegendreInputs.primesLT (r.cut n b.hi)).filter (fun q : ℕ => r.cut n b.lo ≤ (q:ℝ))

def lcmSignal (Q S : Finset ℕ) (w : ℕ → ℝ) : HardSignal (ℕ × ℕ) :=
  ⟨Q ×ˢ lcmSupport S, fun i => w i.1 * lcmCoeff S (selbergCoeff S) i.2,
    fun i => (i.1 : ℝ)*i.2⟩

def tripleSignal (Q S : Finset ℕ) (w : ℕ → ℝ) : HardSignal (ℕ × (ℕ × ℕ)) :=
  ⟨Q ×ˢ (S ×ˢ S), fun i => w i.1 * (selbergCoeff S i.2.1 * selbergCoeff S i.2.2),
    fun i => (i.1 : ℝ)*Nat.lcm i.2.1 i.2.2⟩

def squareWeight (r : BandRow) (n : ℕ) (share : ℚ) (q : ℕ) : ℝ :=
  ((r.kernel n).W - (r.kernel n).w q) * (share : ℝ)

theorem lcmSignal_error (r : BandRow) (n : ℕ) (b : OuterBlock) (rad cut share : ℚ)
    (hδ : r.delta = 0) :
    let Q := blockPrimes r n b
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    (∑ q ∈ Q, (OuterKernel.square rad cut share).remainderAt r n q) =
      (lcmSignal Q S (squareWeight r n share)).error ((n : ℝ)^2) (2*n) := by
  simp only [HardSignal.error, lcmSignal, sum_product, OuterKernel.remainderAt,
    squareWeight, hδ, Rat.cast_zero, Finset.mul_sum, mul_assoc]

theorem tripleSignal_error (sq : SelbergAPI) (Q S : Finset ℕ) (w : ℕ → ℝ) (x h : ℝ) :
    (lcmSignal Q S w).error x h = (tripleSignal Q S w).error x h := by
  simp only [HardSignal.error, lcmSignal, tripleSignal, sum_product, mul_assoc,
    ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (w q * ·)
  simpa only [mul_assoc, Finset.mul_sum] using
    (sq.lcm S (selbergCoeff S) (fun m => latticeError x h ((q:ℝ)*m) 0 0)).symm

inductive SquareLayout | lcm | ge deriving DecidableEq

structure SpectralSplit where
  layout : SquareLayout
  order : ℕ
  dcCap : ℚ
  acCap : ℚ
  deriving DecidableEq

def SpectralSplit.check (v : SpectralSplit) (b : OuterBlock) : Bool :=
  decide (1 ≤ v.order ∧ 0 ≤ v.dcCap ∧ 0 ≤ v.acCap ∧ v.dcCap + v.acCap ≤ b.oscillation)

/-- Two independent analytic tasks on fixed original coefficients. -/
def SpectralSplit.Paid (v : SpectralSplit) (r : BandRow) (b : OuterBlock)
    (rad cut share : ℚ) (constant : Bool) : Prop :=
  OnRow r fun n =>
    let Q := blockPrimes r n b
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    let w := squareWeight r n share
    let test {ι : Type} (a : HardSignal ι) :=
      if constant then a.dc v.order ≤ r.unitMass n * v.dcCap
      else a.ac ((n:ℝ)^2) (2*n) v.order ≤ r.unitMass n * v.acCap
    match v.layout with
    | .lcm => test (lcmSignal Q S w)
    | .ge => test (tripleSignal Q S w)

theorem squareOsc_of_split (f : FourierAPI) (sq : SelbergAPI) (r : BandRow) (j : BlockJob)
    (rad cut share : ℚ) (model : j.model = .square rad cut share) (hδ : r.delta = 0)
    (mass : OnRow r fun n => 0 ≤ r.unitMass n) (v : SpectralSplit)
    (ck : v.check j.block = true) (dc : v.Paid r j.block rad cut share true)
    (ac : v.Paid r j.block rad cut share false) : OscillationJob r j := by
  obtain ⟨hk, _, _, cap⟩ := of_decide_eq_true ck
  intro n hn hc
  have d := dc n hn hc
  have a := ac n hn hc
  change (∑ q ∈ blockPrimes r n j.block, j.model.remainderAt r n q) ≤ _
  rw [model, lcmSignal_error _ _ _ _ _ _ hδ]
  have finish {ι : Type} (s : HardSignal ι) (e : ι ≃ ℕ)
      (D : s.dc v.order ≤ r.unitMass n * v.dcCap)
      (A : s.ac ((n:ℝ)^2) (2*n) v.order ≤ r.unitMass n * v.acCap) :
      s.error ((n:ℝ)^2) (2*n) ≤ r.unitMass n * j.block.oscillation := by
    apply (le_abs_self _).trans ((s.original_bound e f _ _ _ hk).trans ((add_le_add D A).trans ?_))
    rw [← mul_add, ← Rat.cast_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (mass n hn hc)
  cases he : v.layout with
  | lcm =>
    simp only [he, Bool.false_eq_true, ite_false, ite_true] at d a
    exact finish _ Nat.pairEquiv d a
  | ge =>
    simp only [he, Bool.false_eq_true, ite_false, ite_true] at d a
    rw [tripleSignal_error sq]
    exact finish _ (((Equiv.refl ℕ).prodCongr Nat.pairEquiv).trans Nat.pairEquiv) d a

end
end LegendreP2.Proofs.G28
