import LegendreP2.Skeleton.SieveSquare

/-!
# The divisor sum on the two events of S1, WEIGHTS §4

On a sifted integer only the divisor 1 contributes. When deleting one
prime leaves a sifted quotient, the only other possible divisor in the
support is that prime itself.
-/

noncomputable section
open Finset LegendreP2.Skeleton

namespace LegendreP2.Proofs.G12

theorem support_divClosed {R C : ℝ} (hr : 1 < R) : divClosed (gramSupport R C) := by
  have h1 : 1 ∈ gramSupport R C := by
    simpa [gramSupport, Nat.lt_ceil] using hr
  refine ⟨h1, fun d hd => ?_, fun d hd e hed => ?_⟩
  · obtain ⟨_, hdpos, hsq, _⟩ := mem_filter.mp hd
    exact ⟨hdpos, hsq⟩
  · obtain ⟨hdR, hdpos, hsq, hpr⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hdpos hed).trans_lt (mem_range.mp hdR)),
      Nat.pos_of_dvd_of_pos hed hdpos, hsq.squarefree_of_dvd hed,
      fun p hp => hpr p (Nat.primeFactors_mono hed hdpos.ne' hp)⟩

private theorem support_coprime {R C : ℝ} {d m : ℕ} (hd : d ∈ gramSupport R C)
    (hm : 0 < m) (hs : siftIndicator m C = 1) : d.Coprime m := by
  have hrough : ∀ p ∈ m.primeFactors, C ≤ (p : ℝ) := by
    simpa [siftIndicator] using hs
  obtain ⟨_, hdpos, _, hsmall⟩ := mem_filter.mp hd
  exact Nat.coprime_of_dvd fun p hp hpd hpm =>
    (hsmall p (hp.mem_primeFactors hpd hdpos.ne')).not_ge
      (hrough p (hp.mem_primeFactors hpm hm.ne'))

theorem poly_of_sifted {R C : ℝ} {w : ℕ → ℝ} {b : ℕ} (hw : w 1 = 1)
    (hr : 1 < R) (hs : siftIndicator b C = 1) (hb : 0 < b) :
    divisorPoly (gramSupport R C) w b = 1 := by
  have hone := (support_divClosed (C := C) hr).1
  have hdivs : (gramSupport R C).filter (· ∣ b) = {1} := by
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd, hdb⟩
      exact Nat.eq_one_of_dvd_coprimes (support_coprime hd hb hs) (dvd_refl d) hdb
    · rintro rfl
      exact ⟨hone, one_dvd b⟩
  simp [divisorPoly, hdivs, hw]

theorem poly_of_singleton {R C : ℝ} {w : ℕ → ℝ} {p b : ℕ} (hw : w 1 = 1)
    (hr : 1 < R) (hp : p.Prime) (hpb : p ∣ b) (hs : siftIndicator (b / p) C = 1)
    (hb : 0 < b) :
    divisorPoly (gramSupport R C) w b = 1 + (if p ∈ gramSupport R C then w p else 0) := by
  classical
  let S := gramSupport R C
  have hone : 1 ∈ S := (support_divClosed hr).1
  have hquot := Nat.div_pos (Nat.le_of_dvd hb hpb) hp.pos
  have hcases {d : ℕ} (hd : d ∈ S) (hdb : d ∣ b) : d = 1 ∨ d = p := by
    apply hp.eq_one_or_self_of_dvd
    apply (support_coprime hd hquot hs).dvd_of_dvd_mul_left
    rwa [Nat.div_mul_cancel hpb]
  have hdivs : S.filter (· ∣ b) = insert 1 (if p ∈ S then {p} else ∅) := by
    ext d
    by_cases hpS : p ∈ S
    · simp only [hpS, if_true, mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hd, hdb⟩ => hcases hd hdb,
        fun h => h.elim (fun e => e ▸ ⟨hone, one_dvd b⟩) (fun e => e ▸ ⟨hpS, hpb⟩)⟩
    · simp only [hpS, if_false, insert_empty_eq, mem_filter, mem_singleton]
      exact ⟨fun ⟨hd, hdb⟩ => (hcases hd hdb).resolve_right (fun e => hpS (e ▸ hd)),
        fun e => e ▸ ⟨hone, one_dvd b⟩⟩
  change (∑ d ∈ S.filter (· ∣ b), w d) = 1 + (if p ∈ S then w p else 0)
  rw [hdivs]
  by_cases hpS : p ∈ S <;> simp [hpS, hp.ne_one.symm, hw]

end LegendreP2.Proofs.G12
