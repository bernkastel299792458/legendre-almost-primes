import LegendreP2.Proofs.G25.Quotient
import LegendreP2.Greaves.Singleton

/-! S8 FINITE8, S9 §5. Charge a rough quotient at most once, including when
its first marked prime survives only after division. The wheel may then bound
the weighted number of surviving quotients. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private def shape (k : Greaves) : LegendreP2.Greaves.Params :=
  ⟨k.D, k.g, k.U, k.V, k.z, k.Z⟩

theorem markCharge_le_rough (k : Greaves) (v q : ℕ) (hzq : k.z ≤ q)
    (K : ℝ) (hK : k.W - k.w q ≤ K)
    (hpair : ∀ p ∈ primeBand v k.z (k.cut q), k.w p ≤ K) :
    markCharge k q v ≤ K * siftIndicator v k.z := by
  classical
  let S := primeBand v k.z (k.cut q)
  have hK0 : 0 ≤ K := (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W)).trans hK
  unfold markCharge
  by_cases he : ∃ p ∈ S, LegendreP2.Greaves.Rough (v/p) q
  · obtain ⟨p,hp,hr⟩ := he
    have hnot := LegendreP2.Greaves.mark_exclusive (shape k) hp
    have sum_eq : (∑ j ∈ S, k.w j * siftIndicator (v/j) q) = k.w p := by
      rw [sum_eq_single_of_mem p hp]
      · change ∀ j ∈ (v/p).primeFactors, (q:ℝ) ≤ (j:ℝ) at hr
        simp only [siftIndicator, ite_eq_left hr, mul_one]
      · intro j hj hne
        have hno : ¬ LegendreP2.Greaves.Rough (v/j) q :=
          fun h => hne (LegendreP2.Greaves.mark_unique (shape k) hzq hj hp h)
        change ¬ ∀ p ∈ (v/j).primeFactors, (q:ℝ) ≤ (p:ℝ) at hno
        simp only [siftIndicator, ite_eq_right hno, mul_zero]
    have hclean : LegendreP2.Greaves.Rough v k.z := by
      obtain ⟨hpf, hzp, _⟩ := mem_filter.mp hp
      obtain ⟨hpp, hpd, hv⟩ := Nat.mem_primeFactors.mp hpf
      have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hpd) hpp.pos
      intro j hj
      obtain ⟨hjprime,hjd,_⟩ := Nat.mem_primeFactors.mp hj
      rw [← Nat.div_mul_cancel hpd] at hjd
      rcases hjprime.dvd_mul.mp hjd with h | h
      · exact hzq.trans (hr j (hjprime.mem_primeFactors h hpos.ne'))
      · exact (Nat.prime_dvd_prime_iff_eq hjprime hpp).mp h ▸ hzp
    change ¬ ∀ j ∈ v.primeFactors, k.cut q ≤ (j : ℝ) at hnot
    change ∀ j ∈ v.primeFactors, k.z ≤ (j : ℝ) at hclean
    rw [sum_eq]; simpa only [siftIndicator, if_neg hnot, if_pos hclean, mul_zero,
      zero_add, mul_one] using hpair p hp
  · have hz : (∑ j ∈ S, k.w j * siftIndicator (v/j) q) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hno : ¬ ∀ p ∈ (v/j).primeFactors, (q:ℝ) ≤ p := fun h => he ⟨j,hj,h⟩
      simp only [siftIndicator, if_neg hno, mul_zero]
    rw [hz, add_zero]
    by_cases h : ∀ p ∈ v.primeFactors, k.cut q ≤ (p:ℝ)
    · have hz' : ∀ p ∈ v.primeFactors, k.z ≤ (p:ℝ) :=
        fun p hp => (le_max_left ..).trans (h p hp)
      simpa only [siftIndicator, if_pos h, if_pos hz', mul_one] using hK
    · simp only [siftIndicator, if_neg h, mul_zero]
      split_ifs <;> simp [hK0]

theorem wheel_quotient_bound (r : BandRow) (n q : ℕ) (hq : 0 < q)
    (hzq : (r.kernel n).z ≤ q) (K : ℝ) (hk : (r.kernel n).W - (r.kernel n).w q ≤ K)
    (hp : ∀ v ∈ quotientWindow n q, ∀ p ∈ primeBand v (r.kernel n).z ((r.kernel n).cut q),
      (r.kernel n).w p ≤ K) :
    outerCharge r n q ≤ K * quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) := by
  rw [outerCharge_eq_quotient _ _ _ hq]
  have h := quotientMass_mono r n q (fun v hv => markCharge_le_rough _ v q hzq K hk (hp v hv))
  simpa only [quotientMass, mul_sum, mul_left_comm] using h

/-- Every possible unpaid mark in the wheel branch has p²q<D. Thus the
balance U+2V=1 and q<D^U let the single amplitude W−w(q) pay that mark. -/
theorem wheel_pair_amplitude (k : Greaves) (hk : k.Valid) {p q v : ℕ}
    (hqp : 0 < q) (hq : (q:ℝ) < k.y) (hp : p ∈ primeBand v k.z (k.cut q)) :
    k.w p ≤ k.W - k.w q := by
  obtain ⟨hpf, hzp, hpc⟩ := mem_filter.mp hp
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpf).pos
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hqp
  have hD := (zero_lt_one.trans hk.base)
  have hlog := Real.log_pos hk.base
  simp only [Greaves.cut, lt_max_iff, not_lt.mpr hzp, false_or, lt_min_iff,
    Real.lt_sqrt hp0.le, lt_div_iff₀ hq0] at hpc
  have hmass := Real.log_lt_log (mul_pos (sq_pos_of_pos hp0) hq0) hpc.2
  rw [Real.log_mul (by positivity) hq0.ne', Real.log_pow] at hmass
  have hy := Real.log_lt_log hq0 hq
  rw [Greaves.y, Real.log_rpow hD] at hy
  let t (a : ℕ) := Real.log a / Real.log k.D
  have ht : t q ≤ k.U := (div_le_iff₀ hlog).mpr hy.le
  have ht2 : 2*t p + t q ≤ 1 := by
    dsimp only [t]
    rw [← mul_div_assoc, ← add_div, div_le_one hlog]; simpa using hmass.le
  have hw (a : ℕ) : k.w a ≤ t a - k.V :=
    (min_le_right ..).trans (min_le_left ..)
  change k.w p ≤ k.U-k.V-k.w q
  linarith only [hw p, hw q, ht, ht2, hk.balance]

theorem wheel_amplitude_bound (r : BandRow) (n q : ℕ) (hq : 0 < q)
    (hk : (r.kernel n).Valid) (hzq : (r.kernel n).z ≤ q)
    (hy : (q:ℝ) < (r.kernel n).y) :
    outerCharge r n q ≤ ((r.kernel n).W - (r.kernel n).w q) *
      quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) :=
  wheel_quotient_bound r n q hq hzq _ le_rfl
    (fun _ _ _ h => wheel_pair_amplitude _ hk hq hy h)

end
end LegendreP2.Proofs.G25
