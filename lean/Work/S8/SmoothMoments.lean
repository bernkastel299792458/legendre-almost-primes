import LegendreP2.Proofs.Q6.SmoothTreeGrid
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Set MeasureTheory Finset Q6
open private smoothRate_le from LegendreP2.Proofs.Q6.SmoothTreeGrid
noncomputable section
set_option maxHeartbeats 0

abbrev tail (K : ℕ) (a : ℝ) := (K:ℝ)^(a-1)/(1-a)

/-- All positive Fourier frequencies strictly beyond the integer cutoff. -/
theorem power_tail (K : ℕ) (hp : 0<K) (a : ℝ) (ha : a<1) :
    ∑' i : ℕ, ((i+K+1:ℕ):ℝ)^(a-2) ≤ tail K a := by
  have pos : 0<(K:ℝ) := Nat.cast_pos.mpr hp
  have exponent : a-2 < -1 := by linarith
  have anti : AntitoneOn (fun x : ℝ => x^(a-2)) (Ici (K:ℝ)) :=
    fun x hx y _ order => Real.rpow_le_rpow_of_nonpos (pos.trans_le hx) order (by linarith)
  apply (anti.tsum_comp_add_le_integral K (integrableOn_Ioi_rpow_of_lt exponent pos)
    (fun x hx => Real.rpow_nonneg ((pos.trans hx).le) _)).trans
  rw [integral_Ioi_rpow_of_lt exponent pos]
  unfold tail
  rw [show a-2+1=a-1 by ring,show 1-a= -(a-1) by ring,div_neg,neg_div]

private theorem power_summable (K : ℕ) (a : ℝ) (ha : a<1) :
    Summable (fun i : ℕ => ((i+K+1:ℕ):ℝ)^(a-2)) := by
  have h := ((Real.summable_nat_rpow).mpr (show a-2 < -1 by linarith))
  simpa [Nat.add_assoc] using (summable_nat_add_iff (K+1)).mpr h

/-- A power envelope on each spatial term charges its own exponent in the infinite tail. -/
theorem sum_tail {ι : Type*} (cols : Finset ι) (c a : ι → ℝ)
    (K : ℕ) (hp : 0<K) (f : ℕ → ℝ)
    (c0 : ∀ j∈cols, 0≤c j) (small : ∀ j∈cols, a j<1)
    (bound : ∀ i : ℕ, f i ≤ ∑ j∈cols, c j*((i+K+1:ℕ):ℝ)^(a j-2)) :
    ∑' i : ℕ, f i ≤ ∑ j∈cols, c j*tail K (a j) := by
  apply tsum_le_of_sum_le'
  · exact sum_nonneg fun j hj => mul_nonneg (c0 j hj)
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith [small j hj]))
  intro S
  apply (sum_le_sum fun i _ => bound i).trans
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (c0 j hj)
  exact ((power_summable K (a j) (small j hj)).sum_le_tsum S
    (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (power_tail K hp (a j) (small j hj))

/-- Apply the power envelopes to Q6's actual infinite series for one trapezoidal sieve box. -/
theorem box_tail {ι : Type*} (cols : Finset ι) (c a : ι → ℝ) (K : ℕ) (hp : 0<K)
    (outer : Bool) (U V d L α δ : ℝ) (n : ℕ) (u : 0<U) (v : 0<V)
    (δ0 : 0<δ) (δ1 : δ≤1) (nn : 0<n)
    (c0 : ∀ j∈cols, 0≤c j) (small : ∀ j∈cols, a j<1)
    (fees : ∀ k : ℕ, K<k → treeFee outer U V d L ((n:ℝ)^2/2) n α k ≤ ∑ j∈cols, c j*(k:ℝ)^(a j)) :
    ∑' i : ℕ, treeSmoothTerm outer U V d L α δ n (i+K) ≤
      ∑ j∈cols, (c j*(U*V/(π^2*(δ*n))))*tail K (a j) := by
  have n0 : (0:ℝ)<n := Nat.cast_pos.mpr nn
  let B := U*V/(π^2*(δ*n))
  have bp : 0≤B := by dsimp [B]; positivity
  apply sum_tail cols (fun j => c j*B) a K hp _ (fun j hj=>mul_nonneg (c0 j hj) bp) small
  intro i
  let k : ℕ := i+K+1
  have k0 : (0:ℝ)<k := by dsimp [k]; positivity
  have non : 0 ≤ smoothRate (U/2) (V/2) U V k ((1-δ)*n) (δ*n) := by
    unfold smoothRate
    apply div_nonneg _ (by positivity)
    exact le_min zero_le_one (le_min (div_nonneg (by have := sub_nonneg.mpr δ1; positivity) (by positivity))
      (div_nonneg (by positivity) (by positivity)))
  have rate := smoothRate_le U V k ((1-δ)*n) (δ*n) u v (by dsimp [k];omega) (mul_pos δ0 n0)
  have fp := fees k (by dsimp [k];omega)
  have sump : 0 ≤ ∑ j∈cols, c j*(k:ℝ)^(a j) := sum_nonneg fun j hj =>
    mul_nonneg (c0 j hj) (Real.rpow_nonneg k0.le _)
  have h := mul_le_mul fp rate non sump
  unfold treeSmoothTerm
  rw [← Nat.cast_succ (i+K)]
  apply h.trans
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  change c j*(k:ℝ)^(a j)*(B*(1/(k:ℝ)^2)) ≤ c j*B*(k:ℝ)^(a j-2)
  rw [Real.rpow_sub k0,Real.rpow_two]
  ring_nf <;> exact le_rfl

/-- A certified finite head and separate moment bounds pay the entire infinite series. -/
theorem box_all {ι : Type*} (cols : Finset ι) (c a : ι → ℝ) (K : ℕ) (hp : 0<K)
    (outer : Bool) (U V d L α δ : ℝ) (n : ℕ) (u : 0<U) (v : 0<V)
    (d0 : 0≤d) (L0 : 0≤L) (α0 : 0≤α) (δ0 : 0<δ) (δ1 : δ≤1) (nn : 0<n)
    (c0 : ∀ j∈cols, 0≤c j) (small : ∀ j∈cols, a j<1)
    (fees : ∀ k : ℕ, K<k → treeFee outer U V d L ((n:ℝ)^2/2) n α k ≤ ∑ j∈cols, c j*(k:ℝ)^(a j))
    (F : ℝ) (head : ∑ i ∈ range K, treeSmoothTerm outer U V d L α δ n i ≤ F) :
    ∑' i : ℕ, treeSmoothTerm outer U V d L α δ n i ≤
      F + ∑ j∈cols, (c j*(U*V/(π^2*(δ*n))))*tail K (a j) := by
  have hs := treeSmoothTerm_summable outer U V d L α δ n u v d0 L0 α0 δ0 δ1 nn
  rw [← hs.sum_add_tsum_nat_add K]
  exact add_le_add head (box_tail cols c a K hp outer U V d L α δ n u v δ0 δ1 nn c0 small fees)

#print axioms power_tail
#print axioms box_tail
#print axioms box_all
end
end LegendreP2.Proofs.S8SmoothMoments
