import LegendreP2.Proofs.G13.G2b
import LegendreP2.Proofs.G13.FullGram
import LegendreP2.Skeleton.Inputs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Q5 (B), real-analytic core.  Two-sided bounds for the restricted Selberg Gram sum
`G(R,C) = gram (gramSupport R C)` from the forbidden-prime subtraction (S8 SMOOTH_PROOF §分母,
S9 PROOF §5; Lean: `G13.restricted_gram`, `restricted_gram_exact`, `restricted_gram_twice`) and the
Mertens tiers of `PrimeEstimates` (S5 `mertens_pair`: `E = 5, 2, 0.42` for `log C ≥ 7, 11, 23`).

With `a ≤ log C`, `log R ≤ b`, `I = eᵃ/(eᵃ-1)`, `L = log b - log a`:

* `lower_core`  (any `C ≤ R`, union bound)
    `G(R) - I·(b·L - (b-a) + (b-a)·E/a³ + 1.48·(L + E/a³)) ≤ G(R,C)`;
* `twice_lower` (`R ≤ 2C`) `G(R) - I·(L + E/a³) ≤ G(R,C)`;

and with `log C ≤ a`, `b ≤ log R`:

* `upper_core`  (`R ≤ C²`) `G(R,C) ≤ G(R) - (b·L - (b-a) - (b-a)·E/a³)`;
* `twice_upper` (`R ≤ 2C`) `G(R,C) ≤ G(R) - (L - E/a³)`.

This is exactly the engine's `main_s5.gram(r,c,ell)` (with the 7-tier of `mertens_pair`), but with
the full Gram sum `G(R)` left free; the checkers in `RestrictedCheck` insert K3/G13 floors. -/

noncomputable section
open Finset MeasureTheory intervalIntegral
namespace LegendreP2.Proofs.Q5.RestrictedGram
open LegendreP2.Skeleton
open LegendreInputs (PrimeEstimates endpointBudget)

/-- Mertens tiers of `PrimeEstimates` (two-endpoint error `E/a³`). -/
def Tier (a E : ℝ) : Prop := (23 ≤ a ∧ E = 0.42) ∨ (11 ≤ a ∧ E = 2) ∨ (7 ≤ a ∧ E = 5)

theorem Tier.pos {a E : ℝ} (h : Tier a E) : 7 ≤ a ∧ 0 ≤ E := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> constructor <;> norm_num <;> linarith

theorem Tier.mono {a t E : ℝ} (h : Tier a E) (ht : a ≤ t) : Tier t E := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl ⟨h.trans ht, rfl⟩
  · exact Or.inr (Or.inl ⟨h.trans ht, rfl⟩)
  · exact Or.inr (Or.inr ⟨h.trans ht, rfl⟩)

private theorem mem_lt {p : ℕ} {x : ℝ} : p ∈ LegendreInputs.primesLT x ↔ (p : ℝ) < x ∧ p.Prime := by
  simp only [LegendreInputs.primesLT, Nat.mem_primesBelow, Nat.lt_ceil]

/-- One endpoint: `|H(eᵗ) - (log t + M)| ≤ (E/2)/t³` for `t ≥ a`. -/
theorem endpoint (h : PrimeEstimates) {a E t : ℝ} (ha : Tier a E) (ht : a ≤ t) :
    |LegendreInputs.Hleft (Real.exp t) - (Real.log t + LegendreInputs.mertensConstant)| ≤ E/2/t^3 := by
  rcases ha with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
  · have h' := h.h23 _ (Real.exp_le_exp.mpr (h₁.trans ht))
    simpa only [LegendreInputs.center, Real.log_exp, show (0.42:ℝ)/2 = 21/100 by norm_num] using h'
  · have h' := h.h11 _ (Real.exp_le_exp.mpr (h₁.trans ht))
    simpa only [LegendreInputs.center, Real.log_exp, show (2:ℝ)/2 = 1 by norm_num] using h'
  · have h' := h.h7 _ (Real.exp_le_exp.mpr (h₁.trans ht))
    simpa only [LegendreInputs.center, Real.log_exp, show (5:ℝ)/2 = 5/2 by norm_num] using h'

/-- The primes in `[eᵃ, eᵇ)`. -/
def band (a b : ℝ) : Finset ℕ := LegendreInputs.primesLT (Real.exp b) \ LegendreInputs.primesLT (Real.exp a)

theorem mem_band {a b : ℝ} {p : ℕ} :
    p ∈ band a b ↔ p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b := by
  simp only [band, mem_sdiff, mem_lt, not_and]
  constructor
  · rintro ⟨⟨hb, hp⟩, ha⟩
    exact ⟨hp, le_of_not_gt fun h => ha h hp, hb⟩
  · rintro ⟨hp, ha, hb⟩
    exact ⟨⟨hb, hp⟩, fun h _ => (not_lt_of_ge ha) h⟩

theorem band_sum (a b : ℝ) (hab : a ≤ b) :
    ∑ p ∈ band a b, (p:ℝ)⁻¹ = LegendreInputs.Hleft (Real.exp b) - LegendreInputs.Hleft (Real.exp a) := by
  have hsub : LegendreInputs.primesLT (Real.exp a) ⊆ LegendreInputs.primesLT (Real.exp b) := by
    intro p hp
    exact mem_lt.mpr ⟨(mem_lt.mp hp).1.trans_le (Real.exp_le_exp.mpr hab), (mem_lt.mp hp).2⟩
  rw [band, sum_sdiff_eq_sub hsub]
  rfl

theorem band_two_sided (h : PrimeEstimates) {a b E : ℝ} (ha : Tier a E) (hab : a ≤ b) :
    |∑ p ∈ band a b, (p:ℝ)⁻¹ - (Real.log b - Real.log a)| ≤ E/a^3 := by
  rw [band_sum a b hab]
  have a7 := ha.pos
  have hapos : 0 < a := by linarith
  have L := endpoint h ha le_rfl
  have R := endpoint h ha hab
  have err : E/2/b^3 ≤ E/2/a^3 :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
  have key : E/a^3 = E/2/a^3 + E/2/a^3 := by ring
  rw [abs_le] at L R ⊢
  constructor <;> linarith [L.1, L.2, R.1, R.2, err]

theorem mass_upper (h : PrimeEstimates) (S : Finset ℕ) {a b E : ℝ} (ha : Tier a E) (hab : a ≤ b)
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ Real.log b - Real.log a + E/a^3 := by
  have hsub : S ⊆ band a b := fun p hp => mem_band.mpr (hs p hp)
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) hsub
    (by intros; positivity)
  have := (abs_le.mp (band_two_sided h ha hab)).2
  linarith

theorem mass_lower (h : PrimeEstimates) {a b E : ℝ} (ha : Tier a E) (hab : a ≤ b) :
    Real.log b - Real.log a - E/a^3 ≤ ∑ p ∈ band a b, (p:ℝ)⁻¹ := by
  have := (abs_le.mp (band_two_sided h ha hab)).1
  linarith

/-! ### Logarithmic layers (S7 FOURIER_PROOF §2) -/

private def layer (p : ℕ) (t : ℝ) : ℝ := if Real.log p < t then (p:ℝ)⁻¹ else 0

private theorem integrable_layer (p : ℕ) (a b : ℝ) : IntervalIntegrable (layer p) volume a b := by
  rw [intervalIntegrable_iff]
  change IntegrableOn (Set.indicator (Set.Ioi (Real.log p)) (fun _ : ℝ => (p:ℝ)⁻¹)) _ _
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet]
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (μ := volume) (c := (p:ℝ)⁻¹)
    (a := a) (b := b))).mono_set Set.inter_subset_right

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

private theorem axis {S : Finset ℕ} {a b : ℝ}
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) (p : ℕ) (hp : p ∈ S) :
    a ≤ Real.log p ∧ Real.log p ≤ b := by
  obtain ⟨pr, lo, hi⟩ := hs p hp
  have e : 0 < (p:ℝ) := Nat.cast_pos.mpr pr.pos
  exact ⟨(Real.le_log_iff_exp_le e).mpr lo, ((Real.log_lt_iff_lt_exp e).mpr hi).le⟩

private theorem layer_sum_integral (S : Finset ℕ) {a b : ℝ}
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) :
    ∫ t in a..b, ∑ p ∈ S, layer p t = ∑ p ∈ S, (b - Real.log p)*(p:ℝ)⁻¹ := by
  rw [intervalIntegral.integral_finsetSum (fun p _ => integrable_layer p a b)]
  exact sum_congr rfl (fun p hp => integral_layer p (axis hs p hp).1 (axis hs p hp).2)

private theorem layer_sum_integrable (S : Finset ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => ∑ p ∈ S, layer p t) volume a b := by
  rw [show (fun t => ∑ p ∈ S, layer p t) = (∑ p ∈ S, layer p) from
    funext fun t => (Finset.sum_apply t S layer).symm]
  exact IntervalIntegrable.sum S (fun p _ => integrable_layer p a b)

private theorem layer_filter (S : Finset ℕ) (t : ℝ) :
    ∑ p ∈ S, layer p t = ∑ p ∈ S.filter (fun p : ℕ => Real.log p < t), (p:ℝ)⁻¹ := by
  simp [sum_filter, layer]

private theorem log_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (K : ℝ) :
    ∫ t in a..b, (Real.log t - Real.log a + K) =
      b*(Real.log b - Real.log a) - (b-a) + (b-a)*K := by
  have hb : 0 < b := ha.trans_le hab
  rw [intervalIntegral.integral_add (intervalIntegrable_log'.sub intervalIntegrable_const)
      intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_log' intervalIntegrable_const, integral_log]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Upper weighted prime sum on any subset of the band. -/
theorem weighted_upper (h : PrimeEstimates) (S : Finset ℕ) (a b E U : ℝ)
    (ha : Tier a E) (hab : a ≤ b) (hU : 0 ≤ U)
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) :
    (∑ p ∈ S, (b - Real.log p + U) * (p:ℝ)⁻¹) ≤
      b*(Real.log b - Real.log a) - (b-a) + (b-a)*(E/a^3) +
        U * (Real.log b - Real.log a + E/a^3) := by
  have ha0 : 0 < a := by linarith [ha.pos.1]
  have mono (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∑ p ∈ S, layer p t ≤ Real.log t - Real.log a + E/a^3 := by
    rw [layer_filter]
    apply mass_upper h _ ha ht.1
    intro p hp
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    obtain ⟨pr, lo, _⟩ := hs p hm
    exact ⟨pr, lo, (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr pr.pos)).mp hlt⟩
  have hi := intervalIntegral.integral_mono_on hab (layer_sum_integrable S a b)
    ((intervalIntegrable_log'.sub intervalIntegrable_const).add intervalIntegrable_const) mono
  rw [layer_sum_integral S hs, log_integral ha0 hab] at hi
  simp only [add_mul, sum_add_distrib, ← mul_sum]
  have hb := mul_le_mul_of_nonneg_left (mass_upper h S ha hab hs) hU
  linarith only [hi, hb]

/-- Lower weighted prime sum on the whole band. -/
theorem weighted_lower (h : PrimeEstimates) (a b E : ℝ) (ha : Tier a E) (hab : a ≤ b) :
    b*(Real.log b - Real.log a) - (b-a) - (b-a)*(E/a^3) ≤
      ∑ p ∈ band a b, (b - Real.log p) * (p:ℝ)⁻¹ := by
  have ha0 : 0 < a := by linarith [ha.pos.1]
  have hs : ∀ p ∈ band a b, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b :=
    fun p hp => mem_band.mp hp
  have mono (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Real.log t - Real.log a + -(E/a^3) ≤ ∑ p ∈ band a b, layer p t := by
    rw [layer_filter]
    have eq : (band a b).filter (fun p : ℕ => Real.log p < t) = band a t := by
      ext p
      simp only [mem_filter, mem_band]
      constructor
      · rintro ⟨⟨pr, lo, _⟩, hlt⟩
        exact ⟨pr, lo, (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr pr.pos)).mp hlt⟩
      · rintro ⟨pr, lo, hlt⟩
        exact ⟨⟨pr, lo, hlt.trans_le (Real.exp_le_exp.mpr ht.2)⟩,
          (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr pr.pos)).mpr hlt⟩
    rw [eq]
    have := mass_lower h ha ht.1
    linarith
  have hi := intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_log'.sub intervalIntegrable_const).add intervalIntegrable_const)
    (layer_sum_integrable (band a b) a b) mono
  rw [layer_sum_integral (band a b) hs, log_integral ha0 hab] at hi
  linarith only [hi]

/-! ### Restricted Gram bounds -/

private abbrev forbidden (R C : ℝ) :=
  (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ))

private theorem mem_forbidden {R C : ℝ} {p : ℕ} :
    p ∈ forbidden R C ↔ p.Prime ∧ C ≤ (p:ℝ) ∧ (p:ℝ) < R := by
  simp only [mem_filter, mem_range, Nat.lt_ceil]
  tauto

theorem gram_nonneg (S : Finset ℕ) : 0 ≤ gram S := by unfold gram; positivity

/-- `G(R,C)` is monotone in the cut. -/
theorem gram_mono_cut (R : ℝ) {C C' : ℝ} (h : C ≤ C') :
    gram (gramSupport R C) ≤ gram (gramSupport R C') := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨h1, h2, h3, fun p hp => (h4 p hp).trans_le h⟩
  · intros; positivity

/-- `I = eᵃ/(eᵃ-1)` majorizes `p/(p-1)` for `p ≥ eᵃ`. -/
theorem inflate {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : Real.exp a ≤ p) :
    1/((p:ℝ)-1) ≤ Real.exp a/(Real.exp a-1) * (p:ℝ)⁻¹ := by
  have e1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hp1 : 1 < (p:ℝ) := e1.trans_le hp
  rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith

theorem inflate_ge {a : ℝ} (ha : 0 < a) : 1 ≤ Real.exp a/(Real.exp a-1) := by
  have e1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Lower bound**, any `eᵃ ≤ C ≤ R ≤ eᵇ` (union bound when `R > C²`). -/
theorem lower_core (h : PrimeEstimates) (R C a b E : ℝ) (ha : Tier a E) (hab : a ≤ b)
    (hC : Real.exp a ≤ C) (hCR : C ≤ R) (hR : R ≤ Real.exp b) :
    gram (gramSupport R R) - Real.exp a/(Real.exp a-1) *
      (b*(Real.log b - Real.log a) - (b-a) + (b-a)*(E/a^3) +
        1.48*(Real.log b - Real.log a + E/a^3)) ≤ gram (gramSupport R C) := by
  have a7 := ha.pos
  have ha0 : 0 < a := by linarith
  have hc1 : 1 < C := (Real.one_lt_exp_iff.mpr ha0).trans_le hC
  have hRpos : 0 < R := by linarith
  have hs (p : ℕ) (hp : p ∈ forbidden R C) :
      p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b := by
    obtain ⟨pr, lo, hi⟩ := mem_forbidden.mp hp
    exact ⟨pr, hC.trans lo, hi.trans_le hR⟩
  have local_ (p : ℕ) (hp : p ∈ forbidden R C) :
      gram (gramSupport (R/p) (R/p)) / (p-1:ℝ) ≤
        Real.exp a/(Real.exp a-1) * ((b - Real.log p + 1.48)*(p:ℝ)⁻¹) := by
    obtain ⟨pr, lo, hi⟩ := mem_forbidden.mp hp
    have hp1 : (1 : ℝ) < p := hc1.trans_le lo
    have hpr : (0 : ℝ) < p := by linarith
    have g := (G13.full_gram _ ((one_le_div hpr).mpr hi.le)).2.1
    rw [Real.log_div hRpos.ne' hpr.ne'] at g
    have lR : Real.log R ≤ b := (Real.log_le_iff_le_exp hRpos).mpr hR
    have num : 0 ≤ b - Real.log p + 1.48 :=
      (gram_nonneg _).trans (g.trans (by linarith))
    have fac := inflate ha0 (hC.trans lo)
    calc
      _ ≤ (b - Real.log p + 1.48)/(p-1:ℝ) :=
          div_le_div_of_nonneg_right (g.trans (by linarith)) (by linarith)
      _ = (b - Real.log p + 1.48) * (1/((p:ℝ)-1)) := by ring
      _ ≤ (b - Real.log p + 1.48) * (Real.exp a/(Real.exp a-1) * (p:ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left fac num
      _ = _ := by ring
  have debit := sum_le_sum local_
  rw [← mul_sum] at debit
  have paid := debit.trans (mul_le_mul_of_nonneg_left
    (weighted_upper h _ a b E 1.48 ha hab (by norm_num) hs) (zero_le_one.trans (inflate_ge ha0)))
  have base := G13.restricted_gram R C hc1 hCR
  linarith

/-- **Lower bound**, `R ≤ 2C`: only the cofactor 1 is removed. -/
theorem twice_lower (h : PrimeEstimates) (R C a b E : ℝ) (ha : Tier a E) (hab : a ≤ b)
    (hC : Real.exp a ≤ C) (hR : R ≤ Real.exp b) (h2 : R ≤ 2*C) :
    gram (gramSupport R R) - Real.exp a/(Real.exp a-1) *
      (Real.log b - Real.log a + E/a^3) ≤ gram (gramSupport R C) := by
  have a7 := ha.pos
  have ha0 : 0 < a := by linarith
  have hc1 : 1 < C := (Real.one_lt_exp_iff.mpr ha0).trans_le hC
  have hs (p : ℕ) (hp : p ∈ forbidden R C) :
      p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b := by
    obtain ⟨pr, lo, hi⟩ := mem_forbidden.mp hp
    exact ⟨pr, hC.trans lo, hi.trans_le hR⟩
  have local_ (p : ℕ) (hp : p ∈ forbidden R C) :
      1/(p-1:ℝ) ≤ Real.exp a/(Real.exp a-1) * (p:ℝ)⁻¹ :=
    inflate ha0 (hs p hp).2.1
  have debit := sum_le_sum local_
  rw [← mul_sum] at debit
  have paid := debit.trans (mul_le_mul_of_nonneg_left (mass_upper h _ ha hab hs)
    (zero_le_one.trans (inflate_ge ha0)))
  have base := G13.restricted_gram_twice R C hc1 h2
  linarith

/-- **Upper bound**, `C ≤ eᵃ ≤ eᵇ ≤ R ≤ C²`. -/
theorem upper_core (h : PrimeEstimates) (R C a b E : ℝ) (ha : Tier a E) (hab : a ≤ b)
    (hC : C ≤ Real.exp a) (hR : Real.exp b ≤ R) (hsq : R ≤ C^2) (hc1 : 1 < C) :
    gram (gramSupport R C) ≤ gram (gramSupport R R) -
      (b*(Real.log b - Real.log a) - (b-a) - (b-a)*(E/a^3)) := by
  have hRpos : 0 < R := (Real.exp_pos b).trans_le hR
  have sub : band a b ⊆ forbidden R C := by
    intro p hp
    obtain ⟨pr, lo, hi⟩ := mem_band.mp hp
    exact mem_forbidden.mpr ⟨pr, hC.trans lo, hi.trans_le hR⟩
  have term (p : ℕ) (hp : p ∈ band a b) :
      (b - Real.log p) * (p:ℝ)⁻¹ ≤ gram (gramSupport (R/p) (R/p)) / (p-1:ℝ) := by
    obtain ⟨pr, lo, hi⟩ := mem_band.mp hp
    have hp1 : (1 : ℝ) < p := by
      have := (Real.one_lt_exp_iff.mpr (by linarith [ha.pos.1] : 0 < a))
      linarith
    have hpr : (0 : ℝ) < p := by linarith
    have hpR : (p:ℝ) < R := hi.trans_le hR
    have g := (G13.full_gram _ ((one_le_div hpr).mpr hpR.le)).1
    rw [Real.log_div hRpos.ne' hpr.ne'] at g
    have lR : b ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).mpr hR
    have lp : Real.log p ≤ b := ((Real.log_lt_iff_lt_exp hpr).mpr hi).le
    calc (b - Real.log p) * (p:ℝ)⁻¹ ≤ (b - Real.log p) * (1/((p:ℝ)-1)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [one_div]
          exact inv_anti₀ (by linarith) (by linarith)
      _ ≤ gram (gramSupport (R/p) (R/p)) * (1/((p:ℝ)-1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by
            have : 0 < (p:ℝ) - 1 := by linarith
            positivity)
      _ = _ := by ring
  have s1 := sum_le_sum term
  have s2 : (∑ p ∈ band a b, gram (gramSupport (R/p) (R/p)) / (p-1:ℝ)) ≤
      ∑ p ∈ forbidden R C, gram (gramSupport (R/p) (R/p)) / (p-1:ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    obtain ⟨pr, _, _⟩ := mem_forbidden.mp hp
    have : (1:ℝ) ≤ p := by exact_mod_cast pr.one_le
    exact div_nonneg (gram_nonneg _) (by linarith)
  have low := weighted_lower h a b E ha hab
  have exact_ := G13.restricted_gram_exact R C hc1 hsq
  linarith

/-- **Upper bound**, `C ≤ eᵃ ≤ eᵇ ≤ R ≤ 2C`. -/
theorem twice_upper (h : PrimeEstimates) (R C a b E : ℝ) (ha : Tier a E) (hab : a ≤ b)
    (hC : C ≤ Real.exp a) (hR : Real.exp b ≤ R) (h2 : R ≤ 2*C) (hc1 : 1 < C) :
    gram (gramSupport R C) ≤ gram (gramSupport R R) - (Real.log b - Real.log a - E/a^3) := by
  have sub : band a b ⊆ forbidden R C := by
    intro p hp
    obtain ⟨pr, lo, hi⟩ := mem_band.mp hp
    exact mem_forbidden.mpr ⟨pr, hC.trans lo, hi.trans_le hR⟩
  have s1 : (∑ p ∈ band a b, (p:ℝ)⁻¹) ≤ ∑ p ∈ forbidden R C, 1/(p-1:ℝ) := by
    calc (∑ p ∈ band a b, (p:ℝ)⁻¹) ≤ ∑ p ∈ band a b, 1/(p-1:ℝ) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨pr, _, _⟩ := mem_band.mp hp
          have : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
          rw [one_div]
          exact inv_anti₀ (by linarith) (by linarith)
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg sub
          intro p hp _
          obtain ⟨pr, _, _⟩ := mem_forbidden.mp hp
          have : (1:ℝ) ≤ p := by exact_mod_cast pr.one_le
          exact div_nonneg zero_le_one (by linarith)
  have low := mass_lower h ha hab
  have exact_ := G13.restricted_gram_twice R C hc1 h2
  linarith

end LegendreP2.Proofs.Q5.RestrictedGram
