import LegendreP2.Skeleton.SieveWeight
import LegendreP2.Greaves.Buchstab

/-!
# W2: the repeated-prime term in the second Buchstab expansion

S1, WEIGHTS §2, equation (4a), and S5, ASSEMBLY §1. We apply F3's
unweighted Buchstab identity to the integer and then to its prime quotients.
This keeps the row's curvature multiplier in every marked weight.
-/

namespace LegendreP2.Proofs.G07
open LegendreP2.Skeleton Finset

private theorem buchstab_step {m : ℕ} (hm : 0 < m) {u v : ℝ} (huv : u ≤ v) :
    siftIndicator m u = siftIndicator m v +
      ∑ p ∈ primeBand m u v, siftIndicator (m / p) p := by
  have hI (d : ℕ) (b : ℝ) : siftIndicator d b = LegendreP2.Greaves.I d b := by
    unfold siftIndicator LegendreP2.Greaves.I LegendreP2.Greaves.Rough
    exact congrArg (fun inst : Decidable (∀ p ∈ d.primeFactors, b ≤ (p : ℝ)) =>
      @ite ℝ _ inst 1 0) (Subsingleton.elim _ _)
  have hB : primeBand m u v = LegendreP2.Greaves.factorsBetween m u v := by
    ext p
    simp [primeBand, LegendreP2.Greaves.factorsBetween]
  simpa only [hI, hB] using
    (LegendreP2.Greaves.buchstab hm huv)

private theorem cut_eq_mark (k : Greaves) (hk : k.Valid) {q : ℕ}
    (hz : k.z ≤ q) (hq : (q : ℝ) < k.Z) : k.cut q = q := by
  let P : LegendreP2.Greaves.Params := ⟨k.D, k.g, k.U, k.V, k.z, k.Z⟩
  have hP : P.Admissible := ⟨hk.base, hk.vpos, hk.ordered, hk.u_third,
    hk.degree, by simpa [add_comm] using hk.balance.symm, hk.initial, hk.split,
    hk.terminal, hk.cube⟩
  exact P.cut_eq_of_lt_Z hP hz hq

/-- Removing one occurrence preserves every other prime divisor. It preserves
the marked prime itself exactly when its square divides the original integer. -/
private theorem quotient_mem {m p q : ℕ} (hq : q ∈ m.primeFactors) :
    p ∈ (m / q).primeFactors ↔ p ∈ m.primeFactors ∧ (p ≠ q ∨ q ^ 2 ∣ m) := by
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hv := Nat.div_pos (Nat.le_of_mem_primeFactors hq) hprime.pos
  by_cases he : p = q
  · subst p
    have hsame : q ∈ (m / q).primeFactors ↔ q ^ 2 ∣ m := by
      constructor
      · intro h
        simpa only [pow_two] using
          (Nat.dvd_div_iff_mul_dvd hdvd).mp (Nat.dvd_of_mem_primeFactors h)
      · intro h
        apply hprime.mem_primeFactors _ hv.ne'
        exact (Nat.dvd_div_iff_mul_dvd hdvd).mpr (by simpa only [pow_two] using h)
    simpa [hq] using hsame
  · have hun : m.primeFactors = (m / q).primeFactors ∪ {q} := by
      simpa only [Nat.div_mul_cancel hdvd, hprime.primeFactors] using
        Nat.primeFactors_mul hv.ne' hprime.ne_zero
    rw [hun]
    simp [he]

private theorem lower_marks {m q : ℕ} {u v : ℝ} (hq : q ∈ primeBand m u v) :
    primeBand (m / q) u q = (primeBand m u v).filter (· < q) := by
  obtain ⟨hqf, _, hqv⟩ := mem_filter.mp hq
  ext p
  simp only [primeBand, mem_filter, quotient_mem hqf, Nat.cast_lt]
  constructor
  · rintro ⟨⟨hp, _⟩, hup, hpq⟩
    exact ⟨⟨hp, hup, (Nat.cast_lt.mpr hpq).trans hqv⟩, hpq⟩
  · rintro ⟨⟨hp, hup, _⟩, hpq⟩
    exact ⟨⟨hp, Or.inl hpq.ne⟩, hup, hpq⟩

private theorem upper_marks {m p : ℕ} {u v : ℝ} (hp : p ∈ primeBand m u v) :
    primeBand (m / p) p v = (primeBand m u v).filter (p < ·) ∪
      (if p^2 ∣ m then {p} else ∅) := by
  classical
  obtain ⟨hpf, hup, hpv⟩ := mem_filter.mp hp
  ext q
  simp only [primeBand, mem_filter, mem_union, quotient_mem hpf, Nat.cast_le]
  by_cases he : q = p
  · subst q
    by_cases hsq : p ^ 2 ∣ m <;> simp [hsq, hpf, hpv]
  · have hlow (hlt : p < q) : u ≤ (q : ℝ) := hup.trans (Nat.cast_le.mpr hlt.le)
    by_cases hsq : p ^ 2 ∣ m <;> simp [he, hsq] <;> grind

private theorem inner_step {m p : ℕ} {u v : ℝ} (hp : p ∈ primeBand m u v) :
    siftIndicator (m / p) p = siftIndicator (m / p) v +
      (if p^2 ∣ m then siftIndicator (m / p^2) p else 0) +
      ∑ q ∈ (primeBand m u v).filter (p < ·), siftIndicator (m / p / q) q := by
  classical
  obtain ⟨hpf, _, hpv⟩ := mem_filter.mp hp
  have hv := Nat.div_pos (Nat.le_of_mem_primeFactors hpf) (Nat.pos_of_mem_primeFactors hpf)
  rw [buchstab_step hv hpv.le, upper_marks hp, sum_union]
  · by_cases hsq : p ^ 2 ∣ m
    · simp only [ite_eq_left hsq, sum_singleton]
      simp only [Nat.div_div_eq_div_mul, pow_two]
      ring
    · simp [hsq]
  · refine disjoint_left.mpr fun q hq he => ?_
    by_cases hsq : p ^ 2 ∣ m
    · have heq : q = p := by simpa [hsq] using he
      exact (mem_filter.mp hq).2.ne' heq
    · simp [hsq] at he

private theorem transpose_marks (k : Greaves) (m : ℕ) :
    (∑ p ∈ primeBand m k.z k.Z, k.w p *
        ∑ q ∈ (primeBand m k.z k.Z).filter (p < ·), siftIndicator (m / p / q) q) =
      ∑ q ∈ primeBand m k.z k.Z, ∑ p ∈ primeBand (m / q) k.z q,
        k.w p * siftIndicator (m / q / p) q := by
  classical
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [lower_marks hq, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hpq : p < q <;> simp [hpq, Nat.div_div_eq_div_mul, Nat.mul_comm p q]

private theorem split_marks {m : ℕ} {u v y : ℝ} (huv : u ≤ v) (hvy : v ≤ y)
    (f : ℕ → ℝ) :
    ∑ q ∈ primeBand m u y, f q =
      (∑ q ∈ primeBand m u v, f q) + ∑ q ∈ primeBand m v y, f q := by
  classical
  have hun : primeBand m u y = primeBand m u v ∪ primeBand m v y := by
    ext q
    simp only [primeBand, mem_union, mem_filter]
    grind
  rw [hun, sum_union]
  exact disjoint_left.mpr fun q h₁ h₂ => (mem_filter.mp h₁).2.2.not_ge (mem_filter.mp h₂).2.1

theorem buchstab_diagonal (k : Greaves) (hk : k.Valid) (m : ℕ) (hm : 0 < m) :
    correctedWeight k m = lowerWeight k m +
      ∑ p ∈ (primeBand m k.z k.Z).filter (fun p => p ^ 2 ∣ m),
        k.w p * siftIndicator (m / p ^ 2) p := by
  classical
  let s := primeBand m k.z k.Z
  have hroot : siftIndicator m k.z = siftIndicator m k.Z +
      ∑ p ∈ s, siftIndicator (m / p) p := buchstab_step hm hk.split
  have hcharge : (∑ q ∈ s, markCharge k q (m / q)) =
      ∑ q ∈ s, ((k.W * siftIndicator (m / q) q - k.w q * siftIndicator (m / q) q) +
        ∑ p ∈ primeBand (m / q) k.z q, k.w p * siftIndicator (m / q / p) q) := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨_, hzq, hqZ⟩ := mem_filter.mp hq
    rw [markCharge, cut_eq_mark k hk hzq hqZ, sub_mul]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hcharge
  have hsecond : (∑ p ∈ s, k.w p * siftIndicator (m / p) p) =
      ∑ p ∈ s, ((k.w p * siftIndicator (m / p) k.Z +
          (if p^2 ∣ m then k.w p * siftIndicator (m / p^2) p else 0)) +
        k.w p * ∑ q ∈ s.filter (p < ·), siftIndicator (m / p / q) q) := by
    refine sum_congr rfl fun p hp => ?_
    rw [inner_step hp]
    by_cases hsq : p^2 ∣ m <;> simp [hsq, mul_add, s]
  rw [sum_add_distrib, sum_add_distrib, transpose_marks k m] at hsecond
  unfold correctedWeight lowerWeight positiveAt negativeAt
  rw [split_marks hk.split hk.terminal, sum_filter]
  change k.W * siftIndicator m k.z - ((∑ q ∈ s, markCharge k q (m / q)) + _) - _ =
    k.W * siftIndicator m k.Z + (∑ p ∈ s, k.w p * siftIndicator (m / p) k.Z) - _ - _ + _
  rw [hroot, hcharge, hsecond]
  ring

end LegendreP2.Proofs.G07
