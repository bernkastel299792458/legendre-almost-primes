import LegendreP2.Proofs.G28.Square
import LegendreP2.Proofs.G28.AnalyticWheel

/-! S7 singleton charges. At most one marked divisor can have a q-sifted
cofactor. This gives a hard-window bound from a uniform residual cap. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

theorem remainingMarks_le_cap (k : Skeleton.Greaves) (q b : ℕ) (S : Finset ℕ)
    (hb : 0 < b) (E : ℝ) (hE : 0 ≤ E)
    (cap : ∀ p ∈ primeBand b k.z (k.cut q),
      k.w p - (k.W-k.w q)*(1+(if p ∈ S then selbergCoeff S p else 0))^2 ≤ E) :
    remainingMarks k q S b ≤ E := by
  let B := primeBand b k.z (k.cut q)
  have nonneg (m : ℕ) (u : ℝ) : 0 ≤ siftIndicator m u := by
    unfold siftIndicator; split <;> norm_num
  have mono (p : ℕ) (hp : p ∈ B) : siftIndicator (b/p) q ≤ siftIndicator (b/p) p := by
    obtain ⟨_, hz, hpc⟩ := mem_filter.mp hp
    have hpq := ((lt_min_iff.mp ((lt_max_iff.mp hpc).resolve_left (not_lt.mpr hz))).1).le
    unfold siftIndicator
    split_ifs with hh hy hy <;> try norm_num
    exact hy fun x hx => hpq.trans (hh x hx)
  have hbuch : siftIndicator b k.z = siftIndicator b (k.cut q) +
      ∑ p ∈ B, siftIndicator (b/p) p := by
    have eqI (a : ℕ) (u : ℝ) : LegendreP2.Greaves.I a u = siftIndicator a u := by
      unfold LegendreP2.Greaves.I LegendreP2.Greaves.Rough siftIndicator; split_ifs <;> rfl
    simpa only [eqI, LegendreP2.Greaves.factorsBetween, primeBand, B] using
      LegendreP2.Greaves.buchstab (u := k.z) (v := k.cut q) hb (le_max_left _ _)
  have one : ∑ p ∈ B, siftIndicator (b/p) p ≤ 1 := by
    have h1 : siftIndicator b k.z ≤ 1 := by unfold siftIndicator; split <;> norm_num
    linarith only [h1,hbuch, nonneg b (k.cut q)]
  calc
    _ ≤ ∑ p ∈ B, E*siftIndicator (b/p) p := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul (max_le hE (cap p hp)) (mono p hp) (nonneg _ _) hE
    _ ≤ _ := by rw [← mul_sum]; simpa using mul_le_mul_of_nonneg_left one hE

theorem quotientTotal_le_hardCap (residue : type_of% residue_mass) (r : BandRow)
    (n q : ℕ) (f : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E) (hn : 0 < n) (hq : 0 < q)
    (hard : r.delta = 0) (bound : ∀ b, 0 < b → f b ≤ E) :
    quotientTotal r n q f ≤ E*(2*n/q+1) := by
  let F := fun m : ℕ => if m % q = 0 then (1:ℝ) else 0
  have le_count : quotientTotal r n q f ≤ E*weightedTotal n r.delta F := by
    unfold quotientTotal weightedTotal
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have hmpos := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
    simp only [hard, Rat.cast_zero, windowWeight, ite_eq_left hm, ite_true, one_mul, F,
      ← Nat.dvd_iff_mod_eq_zero]
    split_ifs with h
    · simpa using bound _ (Nat.div_pos (Nat.le_of_dvd hmpos h) hq)
    · simp
  have hr := residue n q 0 0 hn hq hq (by norm_num)
  have hmain : weightedTotal n r.delta F =
      (2*n/q)+latticeError ((n:ℝ)^2) (2*n) q 0 0 := by
    simpa only [hard, Rat.cast_zero, Nat.cast_zero, neg_zero, zero_div, sub_zero,
      one_mul, F] using hr
  have hl : latticeError ((n:ℝ)^2) (2*n) q 0 0 ≤ 1 := by
    simp only [latticeError, ite_true, add_zero]
    linarith only [Int.fract_lt_one (((n:ℝ)^2)/q),
      Int.fract_nonneg (((n:ℝ)^2+2*n)/q)]
  rw [hmain] at le_count
  exact le_count.trans (mul_le_mul_of_nonneg_left (by linarith only [hl]) hE)

#print axioms remainingMarks_le_cap
#print axioms quotientTotal_le_hardCap
end
end LegendreP2.Proofs.G28
