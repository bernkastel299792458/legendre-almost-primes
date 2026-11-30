import LegendreP2.Skeleton.SieveSquare
import LegendreP2.Proofs.G07.SquareCount
import LegendreP2.Proofs.G07.SquareTail
import LegendreP2.Proofs.G07.SquareScale

/-!
# The bad-square cost in a square window (W3)

S1 WEIGHTS §3, (6) and (6a), with the curvature factor of S8 CERT_S8.
A bad integer costs at most the weight bound for any one of its square
prime divisors in the band. Small squares are summed by divisor; large
squares are counted by quotient. All bounds here use the full hard window.
-/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G07

private def curvatureFactor (k : Greaves) : ℝ :=
  9 * k.curve * (k.U - 1/3) / (Real.log k.D)^2

private def squarePrice (k : Greaves) (p : ℕ) : ℝ :=
  min k.W (curvatureFactor k * (Real.log p)^2)

private theorem curvature_nonneg {k : Greaves} (hk : k.Valid) :
    0 ≤ curvatureFactor k := by
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk.curvature)
    (sub_nonneg.mpr hk.u_third.le)) (sq_nonneg _)

private theorem squarePrice_nonneg {k : Greaves} (hk : k.Valid) (p : ℕ) :
    0 ≤ squarePrice k p :=
  le_min (sub_nonneg.mpr hk.ordered.le) (mul_nonneg (curvature_nonneg hk) (sq_nonneg _))

private theorem minFac_weight_le {k : Greaves} (hk : k.Valid) {m p : ℕ}
    (hp : p ∈ m.primeFactors) : k.w m.minFac ≤ squarePrice k p := by
  have hmin := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
    (Nat.dvd_of_mem_primeFactors hp)
  have ha : (1 : ℝ) ≤ m.minFac := by exact_mod_cast Nat.minFac_pos m
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one ha) (Nat.cast_le.mpr hmin)
  apply le_min (min_le_left _ _)
  calc
    k.w m.minFac ≤ k.curve * 9 * (k.U - 1/3) *
        (Real.log m.minFac / Real.log k.D)^2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    _ = curvatureFactor k * (Real.log m.minFac)^2 := by
      unfold curvatureFactor
      ring
    _ ≤ curvatureFactor k * (Real.log p)^2 := by
      apply mul_le_mul_of_nonneg_left _ (curvature_nonneg hk)
      exact pow_le_pow_left₀ (Real.log_nonneg ha) hlog 2

private theorem hard_majorizes_window (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : 0 ≤ δ) :
    0 ≤ windowWeight n δ m ∧ windowWeight n δ m ≤ 1 := by
  unfold windowWeight
  split
  · split
    · norm_num
    · rename_i hd
      have hpos : 0 < δ * (2 * (n : ℝ)) :=
        mul_pos (lt_of_le_of_ne hδ (Ne.symm hd)) (by positivity)
      exact ⟨le_max_left _ _, max_le zero_le_one ((div_le_one hpos).2
        (sub_le_iff_le_add.mpr ((min_le_left _ _).trans (le_add_of_nonneg_right
          (le_max_left _ _)))))⟩
  · norm_num

private def smallSquares (z T : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊T⌋₊).filter fun p : ℕ => z ≤ (p : ℝ)

private theorem smallSquares_card (z : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ((smallSquares z T).card : ℝ) ≤ T := by
  have hcard : (smallSquares z T).card ≤ ⌊T⌋₊ := by
    simpa [smallSquares] using Finset.card_le_card (Finset.filter_subset
      (fun p : ℕ => z ≤ (p : ℝ)) (Finset.Icc 1 ⌊T⌋₊))
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hT)

private def largeSquare (T : ℝ) (m : ℕ) : Prop :=
  ∃ p ∈ m.primeFactors, T < (p : ℝ) ∧ p^2 ∣ m

private theorem charge_by_squares (n : ℕ) (δ : ℝ) (k : Greaves) (hk : k.Valid)
    (hn : 0 < n) (hδ : 0 ≤ δ) (T : ℝ) :
    badTotal n δ k ≤
      (∑ p ∈ smallSquares k.z T,
        (((squareWindow n).filter (fun m => p^2 ∣ m)).card : ℝ) * squarePrice k p) +
      (((squareWindow n).filter (fun m : ℕ => ∃ p : ℕ, p ∈ m.primeFactors ∧
        T < (p : ℝ) ∧ p^2 ∣ m)).card : ℝ) * k.W := by
  classical
  have hW : 0 ≤ k.W := sub_nonneg.mpr hk.ordered.le
  let a (m p : ℕ) : ℝ := if p^2 ∣ m then squarePrice k p else 0
  let b (m : ℕ) : ℝ := if largeSquare T m then k.W else 0
  have ha (m p : ℕ) : 0 ≤ a m p := by
    dsimp [a]; split <;> simp [squarePrice_nonneg hk]
  have hb (m : ℕ) : 0 ≤ b m := by dsimp [b]; split <;> simp [hW]
  have hs (m : ℕ) : 0 ≤ ∑ p ∈ smallSquares k.z T, a m p :=
    Finset.sum_nonneg (fun p _ => ha m p)
  unfold badTotal weightedTotal
  calc
    _ ≤ ∑ m ∈ squareWindow n, ((∑ p ∈ smallSquares k.z T, a m p) + b m) := by
      apply Finset.sum_le_sum
      intro m _
      have hwindow := hard_majorizes_window n m δ hn hδ
      have hcap := add_nonneg (hs m) (hb m)
      have hcost : badCost k m ≤ (∑ p ∈ smallSquares k.z T, a m p) + b m := by
        unfold badCost
        split
        · rename_i hex
          obtain ⟨p, hp, hsq⟩ := hex
          obtain ⟨hpf, hband⟩ := Finset.mem_filter.mp hp
          unfold siftIndicator
          split
          · rw [one_mul]
            have hprice := minFac_weight_le hk hpf
            by_cases hsmall : (p : ℝ) ≤ T
            · have hpS : p ∈ smallSquares k.z T := Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le,
                  Nat.le_floor hsmall⟩, hband.1⟩
              have hpSum := Finset.single_le_sum (s := smallSquares k.z T)
                (f := a m) (fun q _ => ha m q) hpS
              exact hprice.trans ((by simpa [a, hsq] using hpSum :
                squarePrice k p ≤ ∑ q ∈ smallSquares k.z T, a m q).trans
                (le_add_of_nonneg_right (hb m)))
            · have hlarge : largeSquare T m := ⟨p, hpf, lt_of_not_ge hsmall, hsq⟩
              have hbW : b m = k.W := ite_eq_left hlarge
              rw [hbW]
              exact hprice.trans ((min_le_left _ _).trans (le_add_of_nonneg_left (hs m)))
          · simpa using hcap
        · exact hcap
      exact (mul_le_mul_of_nonneg_left hcost hwindow.1).trans
        (mul_le_of_le_one_left hcap hwindow.2)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro p _
        simp [a, ← Finset.sum_filter]
      · simp [b, largeSquare, ← Finset.sum_filter]

private theorem squarePrices_tail (k : Greaves) (hk : k.Valid)
    (hz : Real.exp 1 ≤ k.z-1) (S : Finset ℕ) (hs : ∀ p ∈ S, k.z ≤ (p : ℝ)) :
    ∑ p ∈ S, squarePrice k p / (p : ℝ)^2 ≤
      min (k.W/(k.z-1)) (curvatureFactor k *
        ((Real.log (k.z-1))^2 + 2*Real.log (k.z-1) + 2)/(k.z-1)) := by
  apply le_min
  · calc
      _ ≤ ∑ p ∈ S, k.W * (1 / (p : ℝ)^2) := by
        apply Finset.sum_le_sum
        intro p _
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = k.W * (∑ p ∈ S, 1 / (p : ℝ)^2) := (Finset.mul_sum ..).symm
      _ ≤ k.W * (1 / (k.z-1)) := mul_le_mul_of_nonneg_left
        (square_recip_tail S k.z hz hs) (sub_nonneg.mpr hk.ordered.le)
      _ = _ := by ring
  · calc
      _ ≤ ∑ p ∈ S, curvatureFactor k * ((Real.log p)^2 / (p : ℝ)^2) := by
        apply Finset.sum_le_sum
        intro p _
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = curvatureFactor k * (∑ p ∈ S, (Real.log p)^2 / (p : ℝ)^2) :=
        (Finset.mul_sum ..).symm
      _ ≤ curvatureFactor k * (((Real.log (k.z-1))^2 + 2*Real.log (k.z-1) + 2)/(k.z-1)) :=
        mul_le_mul_of_nonneg_left (square_log_tail S k.z hz hs) (curvature_nonneg hk)
      _ = _ := by ring

/-- Each small square contributes its reciprocal-square main term and one
possible endpoint multiple. The latter costs at most `k.W`. -/
private theorem small_square_charge (n : ℕ) (k : Greaves) (hk : k.Valid)
    (T : ℝ) (hT : 0 ≤ T) :
    (∑ p ∈ smallSquares k.z T,
      (((squareWindow n).filter (fun m => p^2 ∣ m)).card : ℝ) * squarePrice k p) ≤
    2*(n:ℝ) * (∑ p ∈ smallSquares k.z T, squarePrice k p / (p:ℝ)^2) + T*k.W := by
  let S := smallSquares k.z T
  calc
    _ ≤ ∑ p ∈ S, (2*(n:ℝ)*(squarePrice k p / (p:ℝ)^2) + k.W) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp₀ : 0 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      calc
        _ ≤ (2*(n:ℝ)/(p:ℝ)^2+1) * squarePrice k p :=
          mul_le_mul_of_nonneg_right (small_square_count n p hp₀) (squarePrice_nonneg hk p)
        _ = 2*(n:ℝ)*(squarePrice k p / (p:ℝ)^2) + squarePrice k p := by ring
        _ ≤ _ := add_le_add_right (min_le_left _ _) _
    _ = 2*(n:ℝ) * (∑ p ∈ S, squarePrice k p / (p:ℝ)^2) + (S.card : ℝ)*k.W := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (smallSquares_card k.z hT)
      (sub_nonneg.mpr hk.ordered.le)) _

theorem bad_square_bound (n : ℕ) (δ : ℝ) (k : Greaves) (hk : k.Valid)
    (hn : 0 < n) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) (hz : Real.exp 1 ≤ k.z-1)
    (hcut : k.z ≤ ((n:ℝ)^2) ^ (1/3:ℝ)) :
    let x := (n:ℝ)^2
    let tail := k.W * (1 + 1/(n:ℝ)) * x ^ (-(1/6:ℝ))
    let t := Real.log (k.z-1)
    badTotal n δ k ≤ 2*(n:ℝ) * (tail +
      min (k.W/(k.z-1)) (9*k.curve*(k.U-1/3)/(Real.log k.D)^2 *
        (t^2 + 2*t + 2)/(k.z-1))) := by
  classical
  let x := (n : ℝ)^2
  let T := x ^ (1/3 : ℝ)
  let S := smallSquares k.z T
  let B := min (k.W/(k.z-1)) (curvatureFactor k *
    ((Real.log (k.z-1))^2 + 2*Real.log (k.z-1) + 2)/(k.z-1))
  have hT : 0 < T := by change 0 < ((n:ℝ)^2) ^ (1/3:ℝ); linarith [Real.exp_pos 1]
  have hW : 0 ≤ k.W := sub_nonneg.mpr hk.ordered.le
  have htail : (∑ p ∈ S, squarePrice k p / (p:ℝ)^2) ≤ B :=
    squarePrices_tail k hk hz S (fun p hp => (Finset.mem_filter.mp hp).2)
  have hscale : T + (x+2*(n:ℝ))/T^2 =
      2*(n:ℝ)*(1+1/(n:ℝ))*x^(-(1/6:ℝ)) := square_cutoff_identity n hn
  calc
    badTotal n δ k ≤ _ := charge_by_squares n δ k hk hn hδ.1 T
    _ ≤ (2*(n:ℝ)*(∑ p ∈ S, squarePrice k p / (p:ℝ)^2) + T*k.W) +
          (x+2*(n:ℝ))/T^2*k.W :=
      add_le_add (small_square_charge n k hk T hT.le)
        (mul_le_mul_of_nonneg_right (large_square_count n hn T hT) hW)
    _ ≤ (2*(n:ℝ)*B + T*k.W) + (x+2*(n:ℝ))/T^2*k.W := by
      have h := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2*(n:ℝ))
      linarith
    _ = 2*(n:ℝ)*B + (T + (x+2*(n:ℝ))/T^2)*k.W := by ring
    _ = _ := by rw [hscale]; change _ = 2*(n:ℝ)*(k.W*(1+1/(n:ℝ))*x^(-(1/6:ℝ))+B); ring

end LegendreP2.Proofs.G07
