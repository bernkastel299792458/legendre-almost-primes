import LegendreP2.Proofs.G06.Pair
import LegendreP2.Proofs.G06.Mass

/-!
# W1. The corrected Greaves weight with variable curvature

S1, WEIGHTS §§2–3, equations (3) and (5), with the least-prime correction
preceding (6a). The degree test uses the strict endpoint from V7.
-/

noncomputable section
open Finset LegendreP2.Skeleton
open LegendreP2.Greaves (Rough)
namespace LegendreP2.Proofs.G06

private theorem indicator_nonneg (v : ℕ) (b : ℝ) : 0 ≤ siftIndicator v b := by
  unfold siftIndicator
  split <;> norm_num

private theorem single_le_charge (k : Greaves) (hk : k.Valid) (q v : ℕ) :
    (k.W - k.w q) * siftIndicator v (k.cut q) ≤ markCharge k q v := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun p hp =>
    mul_nonneg (LegendreP2.Proofs.G06.greaves_nonneg k hk p (Finset.mem_filter.mp hp).2.1)
      (indicator_nonneg _ _)

private theorem charge_nonneg (k : Greaves) (hk : k.Valid) (v q : ℕ) :
    0 ≤ markCharge k q v :=
  (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (indicator_nonneg v (k.cut q))).trans
    (single_le_charge k hk q v)

private theorem rough_single (k : Greaves) (hk : k.Valid) (q v : ℕ)
    (hs : Rough v (k.cut q)) : k.W - k.w q ≤ markCharge k q v := by
  have hI : siftIndicator v (k.cut q) = 1 := if_pos hs
  simpa only [hI, mul_one] using single_le_charge k hk q v

private theorem min_single (k : Greaves) (hk : k.Valid) (m : ℕ)
    (hp : k.z ≤ (m.minFac : ℝ)) :
    k.W - k.w m.minFac ≤ markCharge k m.minFac (m / m.minFac) := by
  apply rough_single k hk
  intro r hr
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  have hcut : k.cut m.minFac ≤ (m.minFac : ℝ) := max_le hp (min_le_left _ _)
  apply hcut.trans
  exact_mod_cast Nat.minFac_le_of_dvd hrp.two_le
    (hrd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)))

private theorem bad_min_marked (k : Greaves) {m : ℕ} (hm : 0 < m) (hs : Rough m k.z)
    (hb : ∃ p ∈ primeBand m k.z k.y, p ^ 2 ∣ m) :
    m.minFac ∈ primeBand m k.z k.y := by
  obtain ⟨p, hmark, _⟩ := hb
  obtain ⟨hf, _, hy⟩ := Finset.mem_filter.mp hmark
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hf
  have hm1 : m ≠ 1 := fun h => hpp.not_dvd_one (h ▸ hpd)
  have hmin := (Nat.minFac_prime hm1).mem_primeFactors (Nat.minFac_dvd m) hm.ne'
  have hle : (m.minFac : ℝ) ≤ p := by exact_mod_cast Nat.minFac_le_of_dvd hpp.two_le hpd
  exact Finset.mem_filter.mpr ⟨hmin, hs _ hmin, hle.trans_lt hy⟩

theorem greaves_pointwise (k : Greaves) (hk : k.Valid) (m : ℕ)
    (hm : 0 < m) (hdeg : (m : ℝ) < k.D ^ k.g) :
    correctedWeight k m ≤ k.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) := by
  classical
  have hW : 0 ≤ k.W := sub_nonneg.mpr hk.ordered.le
  have hrhs : 0 ≤ k.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) := by
    split <;> simp [hW]
  have hsum : 0 ≤ ∑ q ∈ primeBand m k.z k.y, markCharge k q (m / q) :=
    Finset.sum_nonneg fun q _ => charge_nonneg k hk _ q
  by_cases hs : Rough m k.z
  · have hI : siftIndicator m k.z = 1 := if_pos hs
    by_cases hb : ∃ p ∈ primeBand m k.z k.y, p ^ 2 ∣ m
    · have hp := bad_min_marked k hm hs hb
      have hmark := (min_single k hk m (Finset.mem_filter.mp hp).2.1).trans
        (Finset.single_le_sum (s := primeBand m k.z k.y) (f := fun q => markCharge k q (m / q))
          (fun q _ => charge_nonneg k hk _ q) hp)
      apply le_trans _ hrhs
      simp only [correctedWeight, badCost, if_pos hb, hI, mul_one, one_mul]
      linarith only [hmark]
    · simp only [correctedWeight, badCost, if_neg hb, hI, mul_one, sub_zero]
      by_cases hn : ArithmeticFunction.cardFactors m ≤ 2
      · simpa only [if_pos hn, mul_one, sub_le_self_iff] using hsum
      · simp only [if_neg hn, mul_zero, sub_nonpos]
        by_cases hall : ∀ q ∈ primeBand m k.z k.y, Rough (m / q) (k.cut q)
        · exact mass_debits k hk hm hdeg hs hn hb hall (fun q _ => rough_single k hk q (m / q))
        · push Not at hall
          obtain ⟨b, hbmem, hmiss⟩ := hall
          exact pair_debits k hk hm hs hb hbmem hmiss (charge_nonneg k hk) (min_single k hk m)
  · have hI : siftIndicator m k.z = 0 := if_neg hs
    have hbad : badCost k m = 0 := by
      unfold badCost
      split <;> simp [hI]
    apply le_trans _ hrhs
    simpa only [correctedWeight, hI, hbad, mul_zero, zero_sub, sub_zero, neg_nonpos] using hsum

end LegendreP2.Proofs.G06
