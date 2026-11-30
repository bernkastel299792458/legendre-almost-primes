import LegendreP2.Skeleton.BandsLedger

/-! S5 ASSEMBLY §1 and S9 PROOF §§1,5. Exchange the sum over the square
window with the sum over exterior primes in a left-closed, right-open cell. -/
namespace LegendreP2.Proofs.G22
open LegendreP2.Skeleton Finset

theorem mem_primesLT_iff {q : ℕ} {x : ℝ} :
    q ∈ LegendreInputs.primesLT x ↔ q.Prime ∧ (q : ℝ) < x := by
  rw [LegendreInputs.primesLT, Nat.mem_primesBelow, Nat.lt_ceil, and_comm]

private theorem primeBand_eq_filter (m : ℕ) (hm : m ≠ 0) (a b : ℝ) :
    primeBand m a b = ((LegendreInputs.primesLT b).filter
      (fun q : ℕ => a ≤ (q : ℝ))).filter (fun q => q ∣ m) := by
  ext q
  simp only [primeBand, mem_filter, Nat.mem_primeFactors_of_ne_zero hm, mem_primesLT_iff]
  tauto

theorem outerDebit_eq_sum (r : BandRow) (n : ℕ) (a b : ℚ) :
    outerDebit r n a b = ∑ q ∈ (LegendreInputs.primesLT (r.cut n b)).filter
      (fun q : ℕ => r.cut n a ≤ (q : ℝ)), outerCharge r n q := by
  classical
  let primes := (LegendreInputs.primesLT (r.cut n b)).filter (fun q : ℕ => r.cut n a ≤ (q : ℝ))
  unfold outerDebit outerCharge weightedTotal
  rw [Finset.sum_comm (s := primes)]
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 : m ≠ 0 := (Nat.zero_le (n^2) |>.trans_lt (Finset.mem_Ioo.mp hm).1).ne'
  change windowWeight n r.delta m *
      (∑ q ∈ primeBand m (r.cut n a) (r.cut n b), markCharge (r.kernel n) q (m / q)) =
    ∑ q ∈ primes, windowWeight n r.delta m * (if q ∣ m then markCharge (r.kernel n) q (m / q) else 0)
  rw [primeBand_eq_filter m hm0, Finset.sum_filter, Finset.mul_sum]

end LegendreP2.Proofs.G22
