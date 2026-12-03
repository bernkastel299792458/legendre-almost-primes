import S8.SmoothTreeFee

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Q6 G28 H28 Finset LegendreP2.Skeleton
noncomputable section

def gridBill (Q : Finset ℕ) (x z Y : ℝ) (outer : Bool) (d L α δ : ℝ)
    (n : ℕ) (K : ℕ × ℕ → ℝ) :=
  ∑ ij ∈ treeIndices Q (exp x) z Y,
    let U := oddBoxTop (exp x) ij.1
    let V := oddBoxTop (0.10331*Y) ij.2
    2*(treeRates outer U V d L α ((n:ℝ)^2/2) n (K ij)).total U V ((1-δ)*n) (δ*n)

theorem grid_closed (Q : Finset ℕ) (x z Y : ℝ) (outer : Bool) (d L α δ : ℝ)
    (n : ℕ) (K : ℕ × ℕ → ℝ) (y0 : 0<Y) (dp : 0≤d) (lp : 0≤L) (ap : 0≤α)
    (δ0 : 0<δ) (δh : δ≤1/2) (kp : ∀ i∈treeIndices Q (exp x) z Y, 0<K i) (np : 0<n) :
    treeSmoothCharge Q x z Y outer d L α δ n ≤ gridBill Q x z Y outer d L α δ n K := by
  apply sum_le_sum
  intro ij hi
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply tree_box outer _ _ d L α δ (K ij) n _ _ dp lp ap δ0 δh (kp ij hi) np
  · exact div_pos (exp_pos _) (by positivity)
  · exact div_pos (by positivity) (by positivity)

theorem smooth_odd (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (r : BandRow) (j : OuterBlock) (lev cut : ℚ) (outer : Bool) (n : ℕ)
    (hn : 1 ≤ n) (hδ : 0 < (r.delta:ℝ)) (hδ2 : (r.delta:ℝ) ≤ 1/2) (x₀ x₁ y s L α : ℝ)
    (low : r.cut n j.lo = exp x₀) (high : r.cut n j.hi = exp x₁)
    (xy : x₀ ≤ x₁) (hy : 23 ≤ y) (y0 : y ≤ x₀)
    (hs : 23 ≤ s) (sl : s ≤ x₀ - log 2) (hY : 100 ≤ r.cut n lev)
    (lengthQ : 1 + x₁ ≤ L) (lengthD : 1 + log (0.10331*r.cut n lev) ≤ L)
    (pa : 0 < α) (aw : ∀ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q| ≤ α)
    (K : ℕ × ℕ → ℝ) (kp : ∀ i ∈ treeIndices (blockPrimes r n j) (exp x₁) (r.cut n cut) (r.cut n lev), 0<K i)
    (budget : (∑ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q|)*64 +
      gridBill (blockPrimes r n j) x₁ (r.cut n cut) (r.cut n lev) outer
        (oddPrimeDensity x₀ x₁ s y) L α r.delta n K ≤ r.unitMass n * j.oscillation) :
    (OuterKernel.oddTree lev cut 463181).paysOscillation r n j := by
  apply oddTreeGridSmooth pe rs r j lev cut outer n hn hδ hδ2 x₀ x₁ y s L α low high xy hy y0 hs sl
    hY lengthQ lengthD pa aw
  apply le_trans _ budget
  apply add_le_add le_rfl
  apply grid_closed _ _ _ _ _ _ _ _ _ _ _ (by linarith) _ (by linarith) pa.le hδ hδ2 kp hn
  have yp : 0<y := by linarith
  have sp : 0<s := by linarith
  have rat : 0 ≤ log (x₁/x₀) := log_nonneg ((one_le_div (by linarith)).mpr xy)
  exact le_min (by norm_num) (le_min (by positivity) (by positivity))

#print axioms grid_closed
#print axioms smooth_odd
end
end LegendreP2.Proofs.S8SmoothMoments
