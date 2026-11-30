import LegendreP2.Greaves.Buchstab
import LegendreP2.Skeleton.Bands

/-! S5 MAIN_S5 §§1, 2, 5; S7 EXTENSION_PROOF §4. Turn the root
Buchstab correction and the positive marks into sums over actual quotient
windows. The odd Rosser comparison removes exactly one copy of the mark. -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

def axisPrimes (lo hi : ℝ) : Finset ℕ :=
  (LegendreInputs.primesLT hi).filter fun p => lo ≤ (p : ℝ)

def quotientSift (n : ℕ) (δ : ℝ) (p : ℕ) (b : ℝ) : ℝ :=
  weightedTotal n δ (fun m => if p ∣ m then siftIndicator (m / p) b else 0)

def markedAxis (n : ℕ) (δ lo hi : ℝ) (w cut : ℕ → ℝ) : ℝ :=
  ∑ p ∈ axisPrimes lo hi, w p * quotientSift n δ p (cut p)

theorem markedAxis_eq (n : ℕ) (δ lo hi : ℝ) (w cut : ℕ → ℝ) :
    markedAxis n δ lo hi w cut = weightedTotal n δ (fun m =>
      ∑ p ∈ primeBand m lo hi, w p * siftIndicator (m / p) (cut p)) := by
  classical
  unfold markedAxis quotientSift weightedTotal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have hpos : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
  have he : (axisPrimes lo hi).filter (· ∣ m) = primeBand m lo hi := by
    ext p
    simp only [axisPrimes, LegendreInputs.primesLT, primeBand, Finset.mem_filter,
      Nat.mem_primesBelow, Nat.lt_ceil, Nat.mem_primeFactors, hpos.ne', ne_eq, not_false_eq_true,
      and_true]
    tauto
  rw [← he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p ∣ m <;> simp [h, mul_comm (w p), mul_left_comm, mul_assoc]

theorem markedAxis_total (r : BandRow) (n : ℕ) :
    positiveTotal n r.delta (r.kernel n) - rootTotal r n =
      markedAxis n r.delta (r.kernel n).z (r.kernel n).Z (r.kernel n).w
        (fun _ => (r.kernel n).Z) := by
  rw [markedAxis_eq]
  simp [positiveTotal, rootTotal, positiveAt, weightedTotal, mul_add, Finset.sum_add_distrib]

theorem root_buchstab_axis (r : BandRow) (n : ℕ) (c : ℝ) (hc : c ≤ (r.kernel n).Z) :
    rootTotal r n = (r.kernel n).W * quotientSift n r.delta 1 c -
      markedAxis n r.delta c (r.kernel n).Z (fun _ => (r.kernel n).W) (fun p => p) := by
  classical
  rw [markedAxis_eq, eq_sub_iff_add_eq]
  simp only [rootTotal, quotientSift, weightedTotal, one_dvd, ite_true, Nat.div_one,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
  have hb : siftIndicator m c = siftIndicator m (r.kernel n).Z +
      ∑ p ∈ primeBand m c (r.kernel n).Z, siftIndicator (m / p) p := by
    have hi (q : ℕ) (v : ℝ) : siftIndicator q v = LegendreP2.Greaves.I q v := by
      by_cases h : ∀ p ∈ q.primeFactors, v ≤ (p : ℝ) <;>
        simp [LegendreP2.Greaves.I, LegendreP2.Greaves.Rough, siftIndicator, h]
    have hf : primeBand m c (r.kernel n).Z =
        LegendreP2.Greaves.factorsBetween m c (r.kernel n).Z := by
      ext q
      simp [primeBand, LegendreP2.Greaves.factorsBetween]
    simp_rw [hi, hf]
    exact LegendreP2.Greaves.buchstab hm' hc
  rw [hb, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- A positive quotient above the cutoff 2 is odd, and it misses all odd
primes below the strict cutoff. -/
theorem sift_odd_eq (m : ℕ) (b : ℝ) (hm : 0 < m) (hb : 2 < b) :
    siftIndicator m b = if Odd m then treeIndicator (oddPrimes b) m else 0 := by
  classical
  have hP (p : ℕ) : p ∈ oddPrimes b ↔ (p : ℝ) < b ∧ p.Prime ∧ 2 < p := by
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  have hiff : (∀ p ∈ m.primeFactors, b ≤ (p : ℝ)) ↔
      Odd m ∧ Nat.Coprime m (∏ p ∈ oddPrimes b, p) := by
    rw [Nat.coprime_comm, Nat.coprime_prod_left_iff]
    constructor
    · intro h
      constructor
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro hd
        exact (not_le.mpr hb) (by simpa using h 2 (Nat.prime_two.mem_primeFactors hd hm.ne'))
      · intro p hp
        apply (hP p |>.mp hp).2.1.coprime_iff_not_dvd.mpr
        intro hd
        exact (not_le.mpr (hP p |>.mp hp).1)
          (h p ((hP p |>.mp hp).2.1.mem_primeFactors hd hm.ne'))
    · rintro ⟨hodd, h⟩ p hp
      by_contra! hlt
      have pp := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      by_cases h2 : p = 2
      · subst p
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
      · have hs := h p ((hP p).mpr ⟨hlt, pp, lt_of_le_of_ne pp.two_le (Ne.symm h2)⟩)
        exact pp.coprime_iff_not_dvd.mp hs hd
  simp only [siftIndicator, treeIndicator, hiff]
  split_ifs <;> tauto

/-- Signed tree on the odd quotient of a genuine marked window. -/
def quotientTree (side : TreeSide) (n : ℕ) (δ : ℝ) (p : ℕ) (b : ℝ)
    (tags : ℕ → ℝ) (Y : ℝ) : ℝ :=
  weightedTotal n δ (fun m => if p ∣ m ∧ Odd (m/p) then
    treeAt side (oddPrimes b) tags Y (m/p) else 0)

theorem quotientTree_bounds (rs : RosserAPI) (n : ℕ) (δ : ℝ) (p : ℕ) (b : ℝ)
    (tags : ℕ → ℝ) (Y : ℝ) (hb : 2 < b) :
    quotientTree .lower n δ p b tags Y ≤ quotientSift n δ p b ∧
    quotientSift n δ p b ≤ quotientTree .upper n δ p b tags Y := by
  classical
  have h (m : ℕ) (hm : m ∈ squareWindow n) :
      (if p ∣ m ∧ Odd (m/p) then treeAt .lower (oddPrimes b) tags Y (m/p) else 0) ≤
        (if p ∣ m then siftIndicator (m/p) b else 0) ∧
      (if p ∣ m then siftIndicator (m/p) b else 0) ≤
        (if p ∣ m ∧ Odd (m/p) then treeAt .upper (oddPrimes b) tags Y (m/p) else 0) := by
    by_cases hd : p ∣ m
    · have hpos : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
      have hp : 0 < p := Nat.pos_of_dvd_of_pos hd hpos
      rw [ite_eq_left hd, sift_odd_eq _ _ (Nat.div_pos (Nat.le_of_dvd hpos hd) hp) hb]
      by_cases hodd : Odd (m / p)
      · simpa [hd, hodd] using rs.pointwise (oddPrimes b) tags Y (m / p)
          (fun _ hi => (Finset.mem_filter.mp hi).2.1)
      · simp [hd, hodd]
    · simp [hd]
  have hw (m : ℕ) : 0 ≤ windowWeight n δ m := by
    unfold windowWeight
    split <;> positivity
  constructor
  · exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h m hm).1 (hw m)
  · exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h m hm).2 (hw m)

end LegendreP2.Proofs.G27
