import LegendreP2.Proofs.G12.Support
import LegendreP2.Proofs.G12.OptimalSquare
import LegendreP2.Greaves.Buchstab

/-! S1 WEIGHTS §4 and S7 JOINT_PROOF. Truncate the charge on each singleton
event, using Buchstab's identity to pay at most one copy of the square. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

private theorem sift_lower_cut {b : ℕ} {u v : ℝ} (h : u ≤ v) :
    siftIndicator b v ≤ siftIndicator b u := by
  unfold siftIndicator
  split_ifs with hv hu hu <;> try norm_num
  exact hu (fun p hp => h.trans (hv p hp))

private theorem sift_one_lower {b : ℕ} {u v : ℝ} (h : u ≤ v)
    (hv : siftIndicator b v = 1) : siftIndicator b u = 1 := by
  have yes : ∀ p ∈ b.primeFactors, v ≤ (p:ℝ) := by simpa [siftIndicator] using hv
  exact if_pos (fun p hp => h.trans (yes p hp))

theorem singleton : type_of% LegendreP2.Skeleton.joint_singleton := by
  classical
  intro k hk q b hb hq R C K hr hc hK
  let S := gramSupport R C
  let w := selbergCoeff S
  let P := primeBand b k.z (k.cut q)
  let I := fun p : ℕ => siftIndicator (b/p) q
  let A := K * (divisorPoly S w b)^2
  let V := fun p : ℕ => max 0 (k.w p - K * (1 + (if p ∈ S then w p else 0))^2)
  have hK0 : 0 ≤ K := (sub_nonneg.mpr (min_le_left _ _)).trans hK
  have hA : 0 ≤ A := mul_nonneg hK0 (sq_nonneg _)
  have hw : w 1 = 1 := (G12.optimal_square S (G12.support_divClosed hr)).1
  have cutQ : k.cut q ≤ q := max_le hq.2.1 (min_le_left _ _)
  have typeI (m : ℕ) (t : ℝ) : siftIndicator m t = 0 ∨ siftIndicator m t = 1 := by
    unfold siftIndicator
    split <;> simp
  have primary : (k.W - k.w q) * siftIndicator b (k.cut q) ≤ A * siftIndicator b (k.cut q) := by
    rcases typeI b (k.cut q) with he | he
    · simp [he]
    · have poly := G12.poly_of_sifted hw hr (sift_one_lower hc.2 he) hb
      change divisorPoly S w b = 1 at poly
      simpa only [A, he, poly, one_pow, mul_one] using hK
  have marks : (∑ p ∈ P, k.w p * I p) ≤ ∑ p ∈ P, (A * I p + V p * I p) := by
    apply sum_le_sum
    intro p hp
    change _ ≤ A * siftIndicator (b/p) q + V p * siftIndicator (b/p) q
    rcases typeI (b/p) q with he | he
    · simp [I, he]
    · obtain ⟨hpf, _, _⟩ := mem_filter.mp hp
      have poly := G12.poly_of_singleton hw hr (Nat.prime_of_mem_primeFactors hpf)
        (Nat.dvd_of_mem_primeFactors hpf) (sift_one_lower (hc.2.trans cutQ) he) hb
      change divisorPoly S w b = 1 + (if p ∈ S then w p else 0) at poly
      have diff := le_max_right (0 : ℝ) (k.w p - K * (1 + (if p ∈ S then w p else 0))^2)
      simp only [I, he, mul_one, A, poly, V]
      linarith only [diff]
  have count : siftIndicator b (k.cut q) + ∑ p ∈ P, I p ≤ 1 := by
    have eqI (m : ℕ) (t : ℝ) : LegendreP2.Greaves.I m t = siftIndicator m t := by
      unfold LegendreP2.Greaves.I LegendreP2.Greaves.Rough siftIndicator
      split_ifs <;> rfl
    have buch : siftIndicator b k.z = siftIndicator b (k.cut q) +
        ∑ p ∈ P, siftIndicator (b/p) p := by
      simpa only [eqI, P, LegendreP2.Greaves.factorsBetween, primeBand] using
        LegendreP2.Greaves.buchstab (u := k.z) (v := k.cut q) hb (le_max_left _ _)
    apply (add_le_add_right (sum_le_sum (s := P) (f := I)
      (g := fun p => siftIndicator (b/p) p) (fun p hp =>
        sift_lower_cut ((mem_filter.mp hp).2.2.le.trans cutQ))) _).trans
    rw [← buch]
    rcases typeI b k.z with he | he <;> simp [he]
  change (k.W - k.w q) * siftIndicator b (k.cut q) + _ ≤ A + ∑ p ∈ P, V p * I p
  apply (add_le_add primary marks).trans
  rw [sum_add_distrib, ← mul_sum, ← add_assoc, ← mul_add]
  exact add_le_add_left ((mul_le_mul_of_nonneg_left count hA).trans_eq (mul_one A)) _

#print axioms singleton
end
end LegendreP2.Proofs.H28
