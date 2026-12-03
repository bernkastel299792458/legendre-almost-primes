import LegendreP2.Proofs.H27a.RootFiniteDigits

/-! S8 SMOOTH_PROOF. Combine the verified finite-prime blocks by
symbolic list induction, keeping the large real-log numerators opaque. -/
namespace LegendreP2.Proofs.H27a

structure FeeBlock where
  primes : List ℕ
  fee : ℕ
  valid : (primes.map primeLogFee).sum ≤ fee

private theorem allFees (bs : List FeeBlock) :
    (((bs.map FeeBlock.primes).flatten).map primeLogFee).sum ≤ (bs.map FeeBlock.fee).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,List.sum_cons]
    exact Nat.add_le_add b.valid ih

theorem feeFromBlocks (ps : List ℕ) (bs : List FeeBlock) (n : ℕ)
    (hps : ps = (bs.map FeeBlock.primes).flatten) (hn : (bs.map FeeBlock.fee).sum ≤ n) :
    (ps.map primeLogFee).sum ≤ n := by
  rw [hps]
  exact (allFees bs).trans hn

end LegendreP2.Proofs.H27a
