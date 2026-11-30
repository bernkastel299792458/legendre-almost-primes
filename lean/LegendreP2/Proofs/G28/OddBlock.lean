import LegendreP2.Proofs.G28.TagAverage
import LegendreP2.Proofs.G28.Spectrum

/-! S7 EXTENSION_PROOF and S2 PRIME. Collect the squarefree odd moduli in
the tag average before applying Fourier. Each d has a unique prime set,
so the resulting separated coefficient has absolute value at most one. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

def oddModuli (z : ℝ) : Finset ℕ :=
  (oddPrimes z).powerset.image (fun S => ∏ p ∈ S, p)

def oddAxisCoeff (B : ℕ) (z Y : ℝ) (d : ℕ) : ℝ :=
  oddMeanCoeff (Real.log B * oddEuler B) B z Y d.primeFactors

def oddWindowSum (Q M : Finset ℕ) (w b : ℕ → ℝ) (x h δ : ℝ) : ℝ :=
  ∑ q ∈ Q, w q * ∑ d ∈ M, b d * latticeError x h (2 * (q:ℝ) * d) (1/2) δ

private theorem factors {z : ℝ} {S : Finset ℕ} (hS : S ∈ (oddPrimes z).powerset) :
    (∏ p ∈ S, p).primeFactors = S :=
  Nat.primeFactors_prod (fun p hp => (mem_filter.mp (mem_powerset.mp hS hp)).2.1)

theorem oddTree_block_eq (r : BandRow) (n : ℕ) (j : OuterBlock) (lev cut : ℚ) (B : ℕ) :
    let Q := blockPrimes r n j
    let z := r.cut n cut
    let Y := r.cut n lev
    (∑ q ∈ Q, (OuterKernel.oddTree lev cut B).remainderAt r n q) =
      oddWindowSum Q (oddModuli z) (fun q => (r.kernel n).W - (r.kernel n).w q)
        (oddAxisCoeff B z Y) ((n:ℝ)^2) (2*n) r.delta := by
  dsimp only
  apply sum_congr rfl
  intro q _
  dsimp only [OuterKernel.remainderAt]
  apply congrArg (((r.kernel n).W - (r.kernel n).w q) * ·)
  rw [tagMean_oddExpansion, oddModuli, sum_image]
  · apply sum_congr rfl
    intro S hS
    simp only [oddAxisCoeff, factors hS, Nat.cast_prod]
  · intro s hs t ht eq
    exact (factors hs).symm.trans ((congrArg Nat.primeFactors eq).trans (factors ht))

theorem oddModuli_odd {z : ℝ} {d : ℕ} (hd : d ∈ oddModuli z) : Odd d := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
  apply Finset.prod_induction id Odd (fun _ _ => Odd.mul) (by decide)
  intro p hp
  have h := (mem_filter.mp (mem_powerset.mp hS hp)).2
  exact h.1.odd_of_ne_two h.2.ne'

theorem oddSmall_card (z : ℝ) : ((oddModuli z).filter (· < 128)).card ≤ 64 := by
  have sub : (oddModuli z).filter (· < 128) ⊆ (range 128).filter (fun d => d % 2 = 1) := by
    intro d hd
    obtain ⟨hmem, hlt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_range.mpr hlt, Nat.odd_iff.mp (oddModuli_odd hmem)⟩
  exact (card_le_card sub).trans (by decide)

private theorem hard_error_abs (x h d θ : ℝ) : |latticeError x h d θ 0| ≤ 1 := by
  simp only [latticeError, ite_true]
  apply abs_le.mpr
  constructor <;> linarith only [Int.fract_nonneg (x/d+θ), Int.fract_lt_one (x/d+θ),
    Int.fract_nonneg ((x+h)/d+θ), Int.fract_lt_one ((x+h)/d+θ)]

/-- All small odd moduli in one charge, including d=1. There is one such
charge for the whole prime block, independent of the truncation order. -/
theorem oddSmall_bound (Q : Finset ℕ) (B : ℕ) (z Y x h : ℝ) (w : ℕ → ℝ) :
    |oddWindowSum Q ((oddModuli z).filter (· < 128)) w (oddAxisCoeff B z Y) x h 0| ≤
      (∑ q ∈ Q, |w q|) * 64 := by
  unfold oddWindowSum
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro q _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ (oddModuli z).filter (· < 128), (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      exact (mul_le_mul (oddMeanCoeff_abs_le ..) (hard_error_abs ..) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ 64 := by simpa using (show (((oddModuli z).filter (· < 128)).card : ℝ) ≤ 64 by exact_mod_cast oddSmall_card z)

theorem oddWindowSum_split (Q M : Finset ℕ) (w b : ℕ → ℝ) (x h δ : ℝ) :
    oddWindowSum Q M w b x h δ =
      oddWindowSum Q (M.filter (· < 128)) w b x h δ +
        oddWindowSum Q (M.filter (128 ≤ ·)) w b x h δ := by
  unfold oddWindowSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [← mul_add]
  congr 1
  simpa only [not_lt] using (sum_filter_add_sum_filter_not M (fun d => d < 128)
    (fun d => b d * latticeError x h (2*(q:ℝ)*d) (1/2) δ)).symm

end
end LegendreP2.Proofs.G28
