import LegendreP2.Greaves.Buchstab
import LegendreP2.Skeleton.BandsTasks
import LegendreP2.Skeleton.Wheel

/-! S7 EXTENSION_PROOF §§I, V. Reduce the full exterior debit to a count on
the actual hard quotient window, preserving both endpoints and all marks. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
open scoped BigOperators

private theorem weight_le_linear (k : Skeleton.Greaves) (p : ℕ) :
    k.w p ≤ Real.log p / Real.log k.D - k.V :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- The surviving singleton mark costs at most half the leading weight.
The strict support condition gives the factor of two before taking logs. -/
theorem twice_mark_weight_le (k : Skeleton.Greaves) (hD : 1 < k.D)
    (hbal : 1 = k.U + 2*k.V) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hz : k.z ≤ p) (hc : (p : ℝ) < k.cut q) :
    2 * k.w p ≤ k.W - k.w q := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hs : (p : ℝ) < Real.sqrt (k.D/q) :=
    (lt_min_iff.mp ((lt_max_iff.mp hc).resolve_left (not_lt.mpr hz))).2
  have hprod := (lt_div_iff₀ hqr).mp ((Real.lt_sqrt hpr.le).mp hs)
  have hlog := Real.log_lt_log (by positivity) hprod
  rw [Real.log_mul (by positivity) hqr.ne', Real.log_pow] at hlog
  have hratio : 2 * (Real.log p / Real.log k.D) + Real.log q / Real.log k.D < 1 := by
    rw [← mul_div_assoc, ← add_div, div_lt_one (Real.log_pos hD)]
    simpa using hlog
  unfold Skeleton.Greaves.W
  linarith only [weight_le_linear k p, weight_le_linear k q, hratio, hbal]

private theorem sift_anti (m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    siftIndicator m b ≤ siftIndicator m a := by
  classical
  unfold siftIndicator
  by_cases h : ∀ p ∈ m.primeFactors, b ≤ (p : ℝ)
  · rw [ite_eq_left h, ite_eq_left (fun p (hp : p ∈ m.primeFactors) => hab.trans (h p hp))]
  · rw [ite_eq_right h]; split <;> norm_num

private theorem greavesI_eq (b : ℕ) (z : ℝ) :
    LegendreP2.Greaves.I b z = siftIndicator b z := by
  unfold LegendreP2.Greaves.I LegendreP2.Greaves.Rough siftIndicator
  split_ifs <;> rfl

private theorem factors_eq (b : ℕ) (z y : ℝ) :
    LegendreP2.Greaves.factorsBetween b z y = primeBand b z y := by
  ext p
  simp [LegendreP2.Greaves.factorsBetween, primeBand]

/-- S7's whole-charge bound on the quotient, valid at every legal exterior
prime, including when the unique small prime occurs more than once. -/
theorem markCharge_le_rough (k : Skeleton.Greaves) (hD : 1 < k.D)
    (hbal : 1 = k.U + 2*k.V) (q b : ℕ)
    (hq : 0 < q) (hz : k.z ≤ q) (hb : 0 < b) :
    markCharge k q b ≤ (k.W - k.w q) * siftIndicator b k.z := by
  have hC : 0 ≤ k.W - k.w q := sub_nonneg.mpr (min_le_left _ _)
  have hB : siftIndicator b k.z = siftIndicator b (k.cut q) +
      ∑ p ∈ primeBand b k.z (k.cut q), siftIndicator (b/p) p := by
    simpa only [greavesI_eq, factors_eq] using
      LegendreP2.Greaves.buchstab (u := k.z) (v := k.cut q) hb (le_max_left _ _)
  rw [hB, mul_add, Finset.mul_sum, markCharge]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hmem, hzp, hpc⟩ := Finset.mem_filter.mp hp
  have hbound := twice_mark_weight_le k hD hbal p q (Nat.pos_of_mem_primeFactors hmem) hq hzp hpc
  have hpq : (p : ℝ) ≤ q := hpc.le.trans (max_le hz (min_le_left _ _))
  have hI : 0 ≤ siftIndicator (b/p) q := by unfold siftIndicator; split <;> norm_num
  exact (mul_le_mul_of_nonneg_right (by linarith only [hbound, hC] : k.w p ≤ k.W-k.w q) hI).trans
    (mul_le_mul_of_nonneg_left (sift_anti (b/p) hpq) hC)

private theorem sift_le_coprime (b M : ℕ) (z : ℝ) (hb : 0 < b)
    (hM : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) < z) :
    siftIndicator b z ≤ if b.Coprime M then (1 : ℝ) else 0 := by
  classical
  unfold siftIndicator
  split_ifs with h hcop hcop
  all_goals try norm_num
  obtain ⟨p, hp, hpb, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  exact False.elim ((hM p hp hpM).not_ge (h p (hp.mem_primeFactors hpb hb.ne')))

/-- On a hard row the inner variable runs from floor(n²/q)+1 through
floor((n²+2n)/q), both inclusive. This is the exact unweighted wheel count. -/
theorem outerCharge_le_wheelCount (r : BandRow) (n q M : ℕ) (hD : 1 < (r.kernel n).D)
    (hd : r.delta = 0) (hq : 0 < q) (hz : (r.kernel n).z ≤ q)
    (hM : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) < (r.kernel n).z) :
    outerCharge r n q ≤ ((r.kernel n).W - (r.kernel n).w q) *
      wheelCount M (n^2/q + 1) ((n^2 + 2*n)/q - n^2/q) := by
  classical
  let k := r.kernel n
  have hbal : 1 = k.U + 2*k.V := by
    change 1 = (r.U : ℝ) + 2*(r.V : ℝ)
    rw [BandRow.V, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
    ring
  let start := n^2/q + 1
  let width := (n^2 + 2*n)/q - n^2/q
  let hits := (squareWindow n).filter fun m => q ∣ m ∧ (m/q).Coprime M
  have hC : 0 ≤ k.W - k.w q := sub_nonneg.mpr (min_le_left _ _)
  have hsum : outerCharge r n q ≤ ∑ m ∈ squareWindow n,
      if q ∣ m ∧ (m/q).Coprime M then k.W-k.w q else 0 := by
    unfold outerCharge weightedTotal
    apply Finset.sum_le_sum
    intro m hm
    simp only [hd, Rat.cast_zero, windowWeight, ite_eq_left hm]
    by_cases hqm : q ∣ m
    · have hpos : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
      have hb := Nat.div_pos (Nat.le_of_dvd hpos hqm) hq
      have hmark := (markCharge_le_rough k hD hbal q (m/q) hq hz hb).trans
        (mul_le_mul_of_nonneg_left (sift_le_coprime (m/q) M k.z hb hM) hC)
      by_cases hcop : (m/q).Coprime M <;> simpa [hqm, hcop, k] using hmark
    · simp [hqm]
  have hcard : hits.card = wheelCount M start width := by
    let offset (m : ℕ) := m/q - start
    have hbnd (m : ℕ) (hm : m ∈ hits) : start ≤ m/q ∧ m/q ≤ (n^2+2*n)/q := by
      obtain ⟨hwin, hqm, _⟩ := Finset.mem_filter.mp hm
      obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hwin
      exact ⟨Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hq).mpr (by rwa [Nat.div_mul_cancel hqm])),
        Nat.div_le_div_right ((window_end n m).mp hu)⟩
    apply Finset.card_bij (fun m _ => offset m)
    · intro m hm
      obtain ⟨hl, hu⟩ := hbnd m hm
      have hcop := (Finset.mem_filter.mp hm).2.2
      have he : start + offset m = m/q := by dsimp [offset]; omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, by simpa only [he] using hcop⟩
      dsimp [start, width, offset] at *
      omega
    · intro m hm m' hm' he
      have hl := (hbnd m hm).1
      have hl' := (hbnd m' hm').1
      have hdiv : m/q = m'/q := by dsimp [offset] at he; omega
      simpa [Nat.div_mul_cancel (Finset.mem_filter.mp hm).2.1,
        Nat.div_mul_cancel (Finset.mem_filter.mp hm').2.1] using congrArg (· * q) hdiv
    · intro i hi
      obtain ⟨hir, hcop⟩ := Finset.mem_filter.mp hi
      have hil : i < width := Finset.mem_range.mp hir
      let m := (start+i)*q
      have hmdiv : m/q = start+i := Nat.mul_div_cancel _ hq
      have hmwin : m ∈ squareWindow n := by
        apply Finset.mem_Ioo.mpr
        refine ⟨(Nat.div_lt_iff_lt_mul hq).mp (by dsimp [start]; omega), (window_end n m).mpr ?_⟩
        apply (Nat.le_div_iff_mul_le hq).mp
        dsimp [start, width] at *
        omega
      refine ⟨m, Finset.mem_filter.mpr ⟨hmwin, dvd_mul_left q _, by rwa [hmdiv]⟩, ?_⟩
      dsimp [offset]
      omega
  calc
    _ ≤ _ := hsum
    _ = (k.W-k.w q) * hits.card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by rw [hcard]

#print axioms twice_mark_weight_le
#print axioms markCharge_le_rough
#print axioms outerCharge_le_wheelCount

end LegendreP2.Proofs.G28
