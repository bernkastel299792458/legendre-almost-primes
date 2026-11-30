import LegendreP2.Skeleton.Wheel
import LegendreP2.Rosser.Divisors
import Mathlib.Data.Nat.GCD.BigOperators

/-! S8, FINITE8, «有限上筛的原问题与对偶». Specializing the primal
inequalities to the set of extra primes dividing the actual integer gives F1a. -/

namespace LegendreP2.Proofs.G24

open LegendreP2.Skeleton

theorem wheelMask_bound (r : WheelLP) (h : r.primalOK = true) (m : ℕ) :
    (if m.Coprime (∏ p ∈ r.extra, p) then 1 else 0 : ℚ) ≤
      (r.terms.map fun t => if t.divisor ∣ m then t.coeff else 0).sum := by
  simp only [WheelLP.primalOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨_, primes⟩, supports⟩, feasible⟩ := h
  let mask := r.extra.filter fun p => p ∣ m
  have memMask : mask ∈ r.extra.powerset := Finset.mem_powerset.mpr (Finset.filter_subset ..)
  have emptyMask : m.Coprime (∏ p ∈ r.extra, p) ↔ mask = ∅ := by
    rw [Nat.coprime_comm, Nat.coprime_prod_left_iff, Finset.filter_eq_empty_iff]
    exact forall₂_congr fun p hp => (primes p hp).1.coprime_iff_not_dvd
  have prices : r.maskPrice mask =
      (r.terms.map fun t => if t.divisor ∣ m then t.coeff else 0).sum := by
    unfold WheelLP.maskPrice
    congr 1
    apply List.map_congr_left
    intro t ht
    have hs := supports t ht
    have hd := Rosser.prod_dvd_iff t.support (fun p hp => (primes p (hs hp)).1) m
    have hiff : t.support ⊆ mask ↔ t.divisor ∣ m := by
      constructor
      · exact fun hsub => hd.mpr fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      · exact fun hdiv p hp => Finset.mem_filter.mpr ⟨hs hp, hd.mp hdiv p hp⟩
    simp only [hiff]
  rw [← prices]
  simp only [emptyMask]
  exact feasible mask memMask

end LegendreP2.Proofs.G24
