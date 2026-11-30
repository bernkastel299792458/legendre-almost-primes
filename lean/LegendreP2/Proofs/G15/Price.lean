import LegendreP2.Proofs.G15.Moments
import LegendreP2.Proofs.G15.Wheel

/-! S7 JOINT_PROOF §I and S8 SMOOTH_PROOF, finite-radius pricing.
The rational evaluator uses the strict cutoffs of the skeleton. It sums
squarefree indices in each wheel class before forming the 16 by 16 matrix. -/

open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G15

def priceSupport (N K : ℕ) : Finset ℕ :=
  (range N).filter fun u => 0 < u ∧ Squarefree u ∧ ∀ p ∈ u.primeFactors, p < K

def weightQ (j u : ℕ) : ℚ :=
  ∏ p ∈ u.primeFactors, (1 + (p : ℚ)^(j+1))/(p-1)

def discountQ (j p : ℕ) : ℚ :=
  (1 + ((p : ℚ)-2)*p^(j+1))/(1+(p : ℚ)^(j+1))^2

def massQ (N K j d : ℕ) : ℚ :=
  ∑ u ∈ (priceSupport N K).filter (fun u => u.gcd 210 = d), weightQ j u

def wheelPrice (N K j : ℕ) : ℚ :=
  ∑ d ∈ (210 : ℕ).divisors, ∑ e ∈ (210 : ℕ).divisors,
    massQ N K j d * massQ N K j e * ∏ p ∈ (d.gcd e).primeFactors, discountQ j p

private theorem support_eq (R C : ℝ) :
    gramSupport R C = priceSupport ⌈R⌉₊ ⌈C⌉₊ := by
  ext u
  simp only [gramSupport, priceSupport, mem_filter, Nat.lt_ceil]

private theorem support_closed (N K : ℕ) (hN : 1 < N) : divClosed (priceSupport N K) := by
  refine ⟨by simp [priceSupport, hN], ?_, ?_⟩
  · intro d hd
    exact ⟨(mem_filter.mp hd).2.1, (mem_filter.mp hd).2.2.1⟩
  · intro d hd e he
    rcases mem_filter.mp hd with ⟨hbound, hdpos, hsf, hpr⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hdpos he).trans_lt (mem_range.mp hbound)),
      Nat.pos_of_dvd_of_pos he hdpos, hsf.squarefree_of_dvd he,
      fun p hp => hpr p (Nat.primeFactors_mono he hdpos.ne' hp)⟩

private theorem cast_price (N K j : ℕ) :
    (wheelPrice N K j : ℝ) =
    ∑ d ∈ (210 : ℕ).divisors, ∑ e ∈ (210 : ℕ).divisors,
      classMass (priceSupport N K) j d * classMass (priceSupport N K) j e *
        ∏ p ∈ (d.gcd e).primeFactors, sharedDiscount j p := by
  unfold wheelPrice massQ weightQ discountQ classMass classWeight sharedDiscount
  push_cast
  rfl

/-- Evaluating a rational number bounds the unnormalized moment on the true support. -/
theorem signed_moments_price (R C : ℝ) (hR : 1 < R) (j : ℕ) (hj : j ≤ 1) :
    let S := gramSupport R C
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m : ℝ)^j * |lcmCoeff S (selbergCoeff S) m|) ≤
      (wheelPrice ⌈R⌉₊ ⌈C⌉₊ j : ℝ) := by
  dsimp only
  rw [support_eq, cast_price]
  have hN : 1 < ⌈R⌉₊ := Nat.lt_ceil.mpr (by simpa using hR)
  have hS := support_closed ⌈R⌉₊ ⌈C⌉₊ hN
  exact (LegendreP2.Proofs.G15.signed_moments _ hS j hj).trans (wheel_classes _ hS j)

end LegendreP2.Proofs.G15
