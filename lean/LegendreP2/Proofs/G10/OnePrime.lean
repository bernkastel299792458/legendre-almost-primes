import LegendreP2.Skeleton.SieveRosser

/-! R23, R1 audit_hybrid §§1–2. The first-failure integral in a single
continuous label box, including the endpoints of the box. -/
noncomputable section
open Finset MeasureTheory

namespace LegendreP2.Proofs.G10
open LegendreP2.Skeleton

private lemma oddPrimes_one {z : ℝ} (hz : 3 < z) (hz' : z ≤ 5) :
    oddPrimes z = {3} := by
  ext p
  simp only [oddPrimes, mem_filter, mem_range, Nat.lt_ceil, mem_singleton]
  constructor
  · rintro ⟨hp, hprime, h₀⟩
    have h₅ : p < 5 := by exact_mod_cast hp.trans_le hz'
    interval_cases p <;> norm_num at *
  · rintro rfl
    exact ⟨by simpa using hz, by decide, by decide⟩

private lemma oddEuler_three : oddEuler 3 = 1 := by
  have h : oddPrimes 3 = ∅ := by
    ext p
    simp only [oddPrimes, mem_filter, mem_range, Nat.lt_ceil, notMem_empty, iff_false]
    rintro ⟨hp, _, h₂⟩
    have h₃ : p < 3 := by exact_mod_cast hp
    omega
  simp [oddEuler, h]

private lemma boundary_one_upper (t : ℕ → ℝ) (Y : ℝ) :
    boundaryMass .upper {3} t Y = if Real.log Y ≤ 3 * t 3 then 1/3 else 0 := by
  classical
  have hP : ({3} : Finset ℕ).powerset = {∅, {3}} := by decide
  have hfalse (a : ℕ) : a ≠ 3 → a = 3 → 3*t a < Real.log Y := fun h h' => (h h').elim
  simp [boundaryMass, hP, kept, tested, not_lt, Finset.filter_singleton]
  simp only [and_iff_left hfalse]

private lemma boundary_one_lower (t : ℕ → ℝ) (Y : ℝ) :
    boundaryMass .lower {3} t Y = 0 := by
  classical
  have hP : ({3} : Finset ℕ).powerset = {∅, {3}} := by decide
  simp [boundaryMass, hP, kept, tested, Finset.filter_singleton]

/-- Tail probability of a single continuous tag, including both clipping
regimes. The integrand is a weighted terminal first-failure event. -/
theorem continuous_tag_tail (p a u w : ℝ) (hp : 1 < p) (hu : 0 < u) :
    (∫ v in (0 : ℝ)..1, if u ≤ a / (1 - v / p) then w else 0) =
      max (1 - max 0 (p - p*a/u)) 0 * w := by
  let r := p - p*a/u
  have hcut (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      u ≤ a / (1 - v/p) ↔ r ≤ v := by
    have hp₀ : 0 < p := by linarith
    have hden : 0 < 1 - v/p := by
      rw [sub_pos, div_lt_one hp₀]
      exact hv.2.trans_lt hp
    have hr : r ≤ v ↔ (p-v)*u ≤ p*a := by
      rw [← le_div_iff₀ hu]
      dsimp [r]
      constructor <;> intro h <;> linarith
    rw [le_div_iff₀ hden, hr]
    have hid : u * (1 - v/p) = (p-v)*u/p := by field_simp <;> ring
    rw [hid, div_le_iff₀ hp₀, mul_comm a p]
  have hi : Set.Icc (0 : ℝ) 1 ∩ Set.Ici r = Set.Icc (max 0 r) 1 := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]
    tauto
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ v in Set.Icc (0 : ℝ) 1, (Set.Ici r).indicator (fun _ => w) v := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      simp [Set.indicator, hcut v hv]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ici, hi, setIntegral_const]
      simp [Real.volume_real_Icc, smul_eq_mul, r]

/-- Exact upper boundary for the single-prime sieve, for every positive
logarithmic budget (with no record or ratio assumption). -/
theorem tagMean_one_upper (c B z Y : ℝ) (hz : 3 < z) (hz' : z ≤ 5)
    (hB : 3 < B) (hd : 0 < Real.log Y) :
    tagMean c B z (fun t => boundaryMass .upper (oddPrimes z) t Y) =
      max (1 - max 0 (3 - 9*c/Real.log Y)) 0 / 3 := by
  simp only [tagMean, oddPrimes_one hz hz', sort_singleton, averageTags,
    Nat.cast_ofNat, if_pos hB, boundary_one_upper, Function.update_self, oddEuler_three, div_one]
  have he (v : ℝ) : Real.log Y ≤ 3 * (c / (1-v/3)) ↔
      Real.log Y / 3 ≤ c / (1-v/3) := by constructor <;> intro h <;> linarith
  simp_rw [he]
  rw [continuous_tag_tail 3 c (Real.log Y / 3) (1/3) (by norm_num) (by positivity)]
  congr 4 <;> ring

theorem averaged_boundary_onePrime (side : TreeSide) (c B z Y K : ℝ)
    (hc : 0 < c) (hK : 1 ≤ K) (hz : 3 < z) (hz' : z ≤ 5) (hB : z ≤ B)
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / tagTop c B z) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) ≤
      oddEuler z * layerSum side K (Real.log Y / tagTop c B z) (oddPrimes z).card := by
  have heuler : oddEuler z = 2/3 := by norm_num [oddEuler, oddPrimes_one hz hz']
  have htop : tagTop c B z = c * (3/2) := by
    rw [tagTop, if_pos hB, heuler]
    ring
  let s := Real.log Y / tagTop c B z
  cases side with
  | lower =>
    simp [tagMean, oddPrimes_one hz hz', averageTags, hz.trans_le hB,
      boundary_one_lower, layerSum, sum_range_succ, lossLayer]
  | upper =>
    have hs₁ : 1 ≤ s := by simpa [s] using hs
    have htop₀ : 0 < tagTop c B z := by rw [htop]; positivity
    have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs₁
    have hd : 0 < Real.log Y := (div_pos_iff_of_pos_right htop₀).mp hs₀
    have hratio : 9*c/Real.log Y = 6/s := by
      dsimp [s]
      rw [htop]
      field_simp
      <;> ring
    rw [tagMean_one_upper c B z Y hz hz' (hz.trans_le hB) hd, hratio, heuler,
      oddPrimes_one hz hz']
    change _ ≤ 2/3 * layerSum .upper K s ({3} : Finset ℕ).card
    simp only [card_singleton, layerSum, sum_range_succ, sum_range_zero,
      add_zero, zero_add, reduceCtorEq, ↓reduceIte, lossLayer]
    by_cases h : s < 3
    · have hd' : 2 < 6/s := (lt_div_iff₀ hs₀).2 (by linarith)
      have hr : 3/s ≤ 3*K/s := by gcongr; linarith
      have hdouble : 6/s = 2*(3/s) := by ring
      simp [h]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), max_le_iff]
      constructor
      · have hm := le_max_right (0 : ℝ) (3-6/s)
        linarith
      · linarith
    · have h' : 6/s ≤ 2 := (div_le_iff₀ hs₀).2 (by linarith)
      have hm := le_max_right (0 : ℝ) (3-6/s)
      simp [h, max_eq_right (show 1 - max 0 (3 - 6/s) ≤ 0 by linarith)]

end LegendreP2.Proofs.G10
