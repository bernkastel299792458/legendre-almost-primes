import LegendreP2.Skeleton.Bands
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! S5 LEDGER_S5 §1 and S7 FOURIER_PROOF §2. Bound the loss of Gram mass
from deleting large prime divisors. The logarithmic weight is integrated at
all intermediate strict prefixes, including prime-valued cutoffs. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton LegendreInputs Finset MeasureTheory intervalIntegral
noncomputable section

private theorem mem_lt {p : ℕ} {x : ℝ} : p ∈ primesLT x ↔ (p : ℝ) < x ∧ p.Prime := by
  simp only [primesLT, Nat.mem_primesBelow, Nat.lt_ceil]

def GramTier (a E : ℝ) : Prop := (23 ≤ a ∧ E = 0.42) ∨ (11 ≤ a ∧ E = 2)

private theorem mass (h : PrimeEstimates) (S : Finset ℕ) {a b E : ℝ} (ha : GramTier a E) (hab : a ≤ b)
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p : ℝ) < Real.exp b) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ Real.log b - Real.log a + E/a^3 := by
  have hsub : primesLT (Real.exp a) ⊆ primesLT (Real.exp b) := by
    intro p hp
    exact mem_lt.mpr ⟨(mem_lt.mp hp).1.trans_le (Real.exp_le_exp.mpr hab), (mem_lt.mp hp).2⟩
  have hs' : S ⊆ primesLT (Real.exp b) \ primesLT (Real.exp a) := by
    intro p hp
    obtain ⟨hp', lo, hi⟩ := hs p hp
    exact mem_sdiff.mpr ⟨mem_lt.mpr ⟨hi, hp'⟩, fun m => lo.not_gt (mem_lt.mp m).1⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) hs' (by intros; positivity)
  rw [sum_sdiff_eq_sub hsub] at bound
  change _ ≤ Hleft (Real.exp b) - Hleft (Real.exp a) at bound
  have one (t : ℝ) (ht : a ≤ t) :
      |Hleft (Real.exp t) - (Real.log t + mertensConstant)| ≤ E/2/t^3 := by
    rcases ha with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
    · have h' := h.h23 _ (Real.exp_le_exp.mpr (h₁.trans ht))
      simpa only [center, Real.log_exp, show (0.42:ℝ)/2 = 21/100 by norm_num] using h'
    · have h' := h.h11 _ (Real.exp_le_exp.mpr (h₁.trans ht))
      simpa only [center, Real.log_exp, show (2:ℝ)/2 = 1 by norm_num] using h'
  have hab0 : 0 < a := by rcases ha with h | h <;> linarith [h.1]
  have he : 0 ≤ E/2 := by rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have err : E/2/b^3 ≤ E/2/a^3 :=
    div_le_div_of_nonneg_left he (by positivity) (by gcongr)
  have L := (abs_le.mp (one a le_rfl)).1
  have R := (abs_le.mp (one b hab)).2
  rw [show E/a^3 = 2*(E/2/a^3) by ring]
  linarith only [bound, L, R, err]

private def layer (p : ℕ) (t : ℝ) : ℝ := if Real.log p < t then (p:ℝ)⁻¹ else 0

private theorem integrable_layer (p : ℕ) (a b : ℝ) : IntervalIntegrable (layer p) volume a b := by
  rw [intervalIntegrable_iff]
  change IntegrableOn (Set.indicator (Set.Ioi (Real.log p)) (fun _ : ℝ => (p:ℝ)⁻¹)) _ _
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet]
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (μ := volume) (c := (p:ℝ)⁻¹) (a := a) (b := b))).mono_set Set.inter_subset_right

private theorem integral_layer (p : ℕ) {a b : ℝ} (hl : a ≤ Real.log p) (hr : Real.log p ≤ b) :
    ∫ t in a..b, layer p t = (b-Real.log p)*(p:ℝ)⁻¹ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_layer p a (Real.log p))
    (integrable_layer p (Real.log p) b)]
  have l : (∫ t in a..Real.log p, layer p t) = ∫ _ in a..Real.log p, (0:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le hl fun t ht => if_neg ht.2.not_gt
  have r : (∫ t in Real.log p..b, layer p t) = ∫ _ in Real.log p..b, (p:ℝ)⁻¹ :=
    intervalIntegral.integral_congr_Ioo_of_le hr fun t ht => if_pos ht.1
  rw [l, r]
  simp

/-- Weighted strict prime interval on the logarithmic axis; precisely the
two terms in S7's restricted denominator loss. -/
theorem weightedPrimeLoss (h : PrimeEstimates) (S : Finset ℕ) (a b E : ℝ)
    (ha : GramTier a E) (hab : a ≤ b)
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) :
    (∑ p ∈ S, (b - Real.log p + 1.48) * (p:ℝ)⁻¹) ≤
      b * (Real.log b - Real.log a) - (b-a) + (b-a)*(E/a^3) +
        1.48 * (Real.log b - Real.log a + E/a^3) := by
  have ha0 : 0 < a := by rcases ha with h | h <;> linarith [h.1]
  have axis (p : ℕ) (hp : p ∈ S) : a ≤ Real.log p ∧ Real.log p ≤ b := by
    obtain ⟨pr, lo, hi⟩ := hs p hp
    have e : 0 < (p:ℝ) := Nat.cast_pos.mpr pr.pos
    exact ⟨(Real.le_log_iff_exp_le e).mpr lo, ((Real.log_lt_iff_lt_exp e).mpr hi).le⟩
  have mono (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∑ p ∈ S, layer p t ≤ Real.log t - Real.log a + E/a^3 := by
    rw [show (∑ p ∈ S, layer p t) = ∑ p ∈ S.filter (fun p : ℕ => Real.log p < t), (p:ℝ)⁻¹
      by simp [sum_filter, layer]]
    apply mass h _ ha ht.1
    intro p hp
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    obtain ⟨pr, lo, _⟩ := hs p hm
    exact ⟨pr, lo, (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr pr.pos)).mp hlt⟩
  have si : IntervalIntegrable (fun t => ∑ p ∈ S, layer p t) volume a b := by
    rw [show (fun t => ∑ p ∈ S, layer p t) = (∑ p ∈ S, layer p) from
      funext fun t => (Finset.sum_apply t S layer).symm]
    exact IntervalIntegrable.sum S (fun p _ => integrable_layer p a b)
  have hi := intervalIntegral.integral_mono_on hab si
    ((intervalIntegrable_log'.sub intervalIntegrable_const).add intervalIntegrable_const) mono
  rw [intervalIntegral.integral_finsetSum (fun p _ => integrable_layer p a b)] at hi
  rw [sum_congr rfl (fun p hp => integral_layer p (axis p hp).1 (axis p hp).2)] at hi
  rw [intervalIntegral.integral_add (intervalIntegrable_log'.sub intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_log' intervalIntegrable_const, integral_log] at hi
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  simp only [add_mul, sum_add_distrib, ← mul_sum]
  have hb := mul_le_mul_of_nonneg_left (mass h S ha hab hs) (by norm_num : (0:ℝ) ≤ 1.48)
  linarith only [hi, hb]

/-- The restricted Gram lower bound at actual real radii; the factor
C/(C-1) pays 1/(p-1) for all primes in [C,R). -/
theorem restrictedGram_price (h : PrimeEstimates) (sq : SelbergAPI) (a b E : ℝ)
    (ha : GramTier a E) (hab : a ≤ b) :
    let C := Real.exp a
    let R := Real.exp b
    b + 1.332 - 12 * R^(-(1/3:ℝ)) - C/(C-1) *
      (b*(Real.log b - Real.log a) - (b-a) + (b-a)*(E/a^3) +
        1.48*(Real.log b - Real.log a + E/a^3)) ≤ gram (gramSupport R C) := by
  let C := Real.exp a
  let R := Real.exp b
  let S := (range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p:ℝ))
  have hc : 1 < C := Real.one_lt_exp_iff.mpr (by rcases ha with h | h <;> linarith [h.1])
  have hr : C ≤ R := Real.exp_le_exp.mpr hab
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ C ≤ p ∧ (p:ℝ) < R := by
    obtain ⟨hp', pr, lo⟩ := mem_filter.mp hp
    exact ⟨pr, lo, Nat.lt_ceil.mp (mem_range.mp hp')⟩
  have hpos : 0 ≤ C/(C-1) := div_nonneg (by linarith) (by linarith)
  have localBound (p : ℕ) (hp : p ∈ S) :
      gram (gramSupport (R/p) (R/p)) / (p-1:ℝ) ≤
        C/(C-1) * ((b - Real.log p + 1.48)*(p:ℝ)⁻¹) := by
    obtain ⟨pr, lo, hi⟩ := hs p hp
    have hp1 : (1 : ℝ) < p := hc.trans_le lo
    have hpr : (0 : ℝ) < p := by linarith
    have g := (sq.full _ ((one_le_div hpr).mpr hi.le)).2.1
    rw [Real.log_div (Real.exp_pos b).ne' hpr.ne', Real.log_exp] at g
    have num : 0 ≤ b - Real.log p + 1.48 :=
      (show 0 ≤ gram (gramSupport (R/p) (R/p)) by unfold gram; positivity).trans g
    have factor : 1/(p-1:ℝ) ≤ C/(C-1) * (p:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpr, div_mul_eq_mul_div,
        div_le_div_iff₀ (by linarith) (by linarith)]
      linarith only [lo]
    calc
      _ ≤ (b-Real.log p+1.48)/(p-1:ℝ) := div_le_div_of_nonneg_right g (by linarith)
      _ ≤ _ := by simpa only [one_div, div_eq_mul_inv, one_mul, mul_left_comm, mul_assoc] using
                       mul_le_mul_of_nonneg_left factor num
  have debit := sum_le_sum localBound
  rw [← mul_sum] at debit
  have paid := debit.trans (mul_le_mul_of_nonneg_left (weightedPrimeLoss h S a b E ha hab hs) hpos)
  have base := (sq.full R (hc.le.trans hr)).2.2
  rw [show Real.log R = b from Real.log_exp _] at base
  exact (sub_le_sub base paid).trans (sq.restricted R C hc hr)

end
end LegendreP2.Proofs.G28
