import PrimeAlternative.MovingDeep
import PrimeAlternative.LcmSource.LcmProfile
import PrimeAlternative.LcmSource.RankSchedule
import LegendreP2.Proofs.H28.RankMeans

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

private theorem means_pos (d i : ℕ) : 0 ≤ rankMeans d i := by unfold rankMeans;split <;> norm_num

def localMean (g : ℚ) (d i : ℕ) : ℚ :=
  if i<12 then min (rankMeans d i/g^2) (rankMeans d 12) else rankMeans d 12

private theorem local_pos (g : ℚ) (d i : ℕ) : 0 ≤ localMean g d i := by
  unfold localMean;split
  · exact le_min (div_nonneg (means_pos _ _) (sq_nonneg _)) (means_pos _ _)
  · exact means_pos _ _

theorem rank_scaled_of_means (R C : ℝ) (r : 1 < R) (z : ℝ) (zp : 1 ≤ z)
    (g u h : ℚ) (gp : 0 < g) (up : 0 ≤ u) (hp : 0 ≤ h) (gram : (g:ℝ) ≤ gram (gramSupport R C))
    (top : log R+1 ≤ z*(u:ℝ)) (d j : ℕ) (degree : d=1 ∨ d=2 ∨ d=4)
    (plain : RankPlain d (rankMeans d 12)) (marked : ∀ i, i<12 → RankMarked d (2^(i+1)) (rankMeans d i))
    (bill : (2:ℚ)^(j*d+j+1)*(rationalPrefix (rankRateQ g u d) j)^(2*d) ≤ h^(2*d))
    (T : Finset ℕ) (box : ∀m∈T,R^2/2^j/2 < (m:ℝ)) :
    (∑ m∈T,(lcmCoeff (gramSupport R C) (selbergCoeff (gramSupport R C)) m)^2) ≤
      (z^4*(h:ℝ))^2*oddBoxTop (R^2) j := by
  let S:=gramSupport R C
  let x : ℚ := (⌈log R⌉₊:ℕ)
  have x0 : 0 ≤ x := by dsimp [x];positivity
  have topx : R ≤ exp (x:ℝ) := by
    rw [←exp_log (zero_lt_one.trans r)]
    exact exp_le_exp.mpr (by dsimp [x];push_cast;exact Nat.le_ceil _)
  have xu : (x:ℝ) ≤ z*u := by
    apply le_trans _ top
    dsimp only [x]
    push_cast
    exact (Nat.ceil_lt_add_one (log_nonneg r.le)).le
  have hG := G12.support_divClosed (C:=C) r
  have unit := (H25.squareAPI.optimal S hG).2.1
  have dp : 0 < d := by rcases degree with rfl|rfl|rfl <;> norm_num
  have rates (i : ℕ) :
      (rankRateQ g x d i:ℝ) ≤ z*(rankRateQ g u d i:ℝ) := by
    have a := (Rat.cast_nonneg (K:=ℝ)).mpr (local_pos g d i)
    change ((localMean g d i*(1+(8/35)*x):ℚ):ℝ) ≤ z*((localMean g d i*(1+(8/35)*u):ℚ):ℝ)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left xu a,mul_le_mul_of_nonneg_right zp a]
  have bins (i : ℕ) (ij : i ≤ j) : rankAxisMass d S (S.filter (fun a:ℕ => oddBin R a=i)) ≤
      oddBoxTop R i*(z*(rankRateQ g u d i:ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (rates i) (by dsimp [oddBoxTop];positivity))
    apply rankAxisBin d i R C r unit g x (rankMeans d 12) (rankMeans d i) (rankRateQ g x d i)
      gp gram topx (means_pos _ _) (means_pos _ _) plain
      (marked i) le_rfl x0
    exact mul_nonneg (local_pos g d i) (by positivity)
  have size (n : ℕ) (hn : n∈S) : (n:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hn).1)
  have prefixScale : rankPartial (fun i => z*(rankRateQ g u d i:ℝ)) j = z*rankPartial (fun i=>(rankRateQ g u d i:ℝ)) j := by
    unfold rankPartial
    rw [mul_sum]
    apply sum_congr rfl;intro i _;ring
  have first := rankPowerBill d j (rankRateQ g u d) h dp bill
  have bound : (∑m∈T,(lcmCoeff S (selbergCoeff S) m)^2) ≤ (z*(h:ℝ))^2*oddBoxTop (R^2) j := by
    apply rankinBoxEnergy S T hG (selbergCoeff S) R (1/(d:ℝ)) j (zero_lt_one.trans r) (by positivity) size
      (fun i=>z*(rankRateQ g u d i:ℝ)) _ bins box
    rw [prefixScale]
    nlinarith only [mul_le_mul_of_nonneg_right first (sq_nonneg z)]
  have zpow : z ≤ z^4 := by simpa using (pow_le_pow_right₀ zp (by norm_num : 1≤4))
  have hp' := (Rat.cast_nonneg (K:=ℝ)).mpr hp
  have raised := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans zp) hp') (mul_le_mul_of_nonneg_right zpow hp') 2
  exact bound.trans (mul_le_mul_of_nonneg_right raised (by dsimp [oddBoxTop];positivity))

#print axioms rank_scaled_of_means
end
end PrimeAlternative.MovingLcm

