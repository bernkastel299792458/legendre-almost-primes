import LegendreP2.Proofs.H27a.RootPrimeMass
import LegendreP2.Proofs.G27.HardSupport
import LegendreP2.Proofs.G27.BadCheck

/-! S7 EXTENSION_PROOF §4 and S8 SMOOTH_PROOF. Iterate the logarithmic
smooth-support inequality at moving positive real cutoffs. Each step only
uses counts above the preceding threshold. -/

noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton Finset MeasureTheory

theorem smoothCount_le {z y : ℝ} (hy : 0 ≤ y) : roughModuliCount z y ≤ y := by
  unfold roughModuliCount
  have h := card_filter_le (Icc 1 ⌊y⌋₊) (fun d : ℕ => Odd d ∧ Squarefree d ∧
    ∀ p ∈ d.primeFactors, (p:ℝ) < z)
  apply le_trans _ (Nat.floor_le hy)
  exact_mod_cast (show _ ≤ ⌊y⌋₊ by simpa [Nat.card_Icc] using h)

private theorem supportIntegral (z y : ℝ) (hy : 1 ≤ y) :
    ∫ t in (1:ℝ)..y, roughModuliCount z t / t ≤ y := by
  by_cases h : IntervalIntegrable (fun t => roughModuliCount z t / t) volume 1 y
  · have h' := intervalIntegral.integral_mono_on hy h (g := fun _ => (1:ℝ))
      intervalIntegrable_const (fun t ht => (div_le_one (by linarith [ht.1])).mpr
        (smoothCount_le (by linarith [ht.1])))
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h'
    linarith
  · rw [intervalIntegral.integral_undef h]
    linarith

/-- A certified density valid on the logarithmic half-line beginning at u. -/
def CountAt (z : ℝ) (u c : ℚ) : Prop :=
  ∀ y : ℝ, 0 < y → (u:ℝ) ≤ Real.log y → roughModuliCount z y ≤ (c:ℝ)*y

theorem countAt_base (z : ℝ) (u : ℚ) : CountAt z u 1 :=
  fun y hy _ => by simpa using (smoothCount_le (z := z) hy.le)

theorem countAt_step (rs : RosserAPI) {z : ℝ} {s u v c k : ℚ}
    (hz : 2 ≤ z) (hs : Real.log z ≤ (s:ℝ)) (hprev : CountAt z u c)
    (hc : 0 ≤ c) (hv : 0 < v) (hu : u+s ≤ v)
    (hk : c*(s+2)+1 ≤ k*v) (hk0 : 0 ≤ k) : CountAt z v k := by
  intro y hy hylog
  have h1 : 1 ≤ y := (Real.log_nonneg_iff hy).mp ((Rat.cast_pos.mpr hv).le.trans hylog)
  have hmass := (oddPrimeLogMass hz).trans (add_le_add hs (le_refl 2))
  have h := rs.count z y h1
  have cy : 0 ≤ (c:ℝ)*y := mul_nonneg (Rat.cast_nonneg.mpr hc) hy.le
  have primeSum : (∑ p ∈ oddPrimes z, Real.log p * roughModuliCount z (y / p)) ≤
      (c:ℝ)*y*((s:ℝ)+2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hmass cy)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have pp := (mem_filter.mp hp).2.1
    have ph := (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)).le
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
    have hlog := (Real.log_le_log hp0 ph).trans hs
    have hcut : (u:ℝ) + (s:ℝ) ≤ (v:ℝ) := by exact_mod_cast hu
    have hp' := hprev (y/p) (div_pos hy hp0) (by rw [Real.log_div hy.ne' hp0.ne']; linarith)
    exact (mul_le_mul_of_nonneg_left hp' (Real.log_natCast_nonneg _)).trans_eq (by ring)
  have hpay : (c:ℝ)*((s:ℝ)+2)+1 ≤ (k:ℝ)*(v:ℝ) := by exact_mod_cast hk
  have estimate := h.trans (add_le_add primeSum (supportIntegral z y h1))
  have hp := mul_le_mul_of_nonneg_right hpay hy.le
  have hcomp := mul_le_mul_of_nonneg_left hylog (mul_nonneg (Rat.cast_nonneg.mpr hk0) hy.le)
  exact le_of_mul_le_mul_right (by linarith only [estimate,hp,hcomp] :
    roughModuliCount z y * Real.log y ≤ ((k:ℝ)*y) * Real.log y)
    ((Rat.cast_pos.mpr hv).trans_le hylog)

def wheelCost (v : ℚ) : ℚ :=
  if 0 < G27.badExpLower v then min 1 (9216/22050+9216/G27.badExpLower v) else 1

private theorem wheelCost_sound (z : ℝ) (v : ℚ) : 0 ≤ wheelCost v ∧ CountAt z v (wheelCost v) := by
  unfold wheelCost
  split_ifs with h
  · refine ⟨le_min (by norm_num) (by positivity), ?_⟩
    intro y hy hv
    rw [Rat.cast_min, min_mul_of_nonneg _ _ hy.le]
    refine le_min (by simpa using smoothCount_le (z := z) hy.le) ?_
    have hp := (G27.badExpLower_sound v).trans ((Real.exp_le_exp.mpr hv).trans_eq (Real.exp_log hy))
    have hfee := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9216) (Rat.cast_pos.mpr h) hp)
    have h1 : (9216:ℝ) ≤ (9216/(G27.badExpLower v:ℝ))*y := (div_le_iff₀ hy).mp hfee
    push_cast
    linarith only [G27.roughModuli_wheel z y hy.le, h1]
  · exact ⟨by norm_num,countAt_base z v⟩

def supportCost (s v : ℚ) : ℕ → ℚ
  | 0 => wheelCost v
  | j+1 => if 0 < v then min (wheelCost v) ((supportCost s (v-s) j*(s+2)+1)/v) else 1

theorem supportCost_sound (rs : RosserAPI) {z : ℝ} (s v : ℚ)
    (hz : 2 ≤ z) (hs : Real.log z ≤ (s:ℝ)) (hs0 : 0 ≤ s) (j : ℕ) :
    0 ≤ supportCost s v j ∧ CountAt z v (supportCost s v j) := by
  induction j generalizing v with
  | zero => exact wheelCost_sound z v
  | succ j ih =>
    obtain ⟨hc, prev⟩ := ih (v-s)
    rw [supportCost]
    split_ifs with hv
    · have pos : 0 ≤ (supportCost s (v-s) j*(s+2)+1)/v := by positivity
      refine ⟨le_min (wheelCost_sound z v).1 pos, ?_⟩
      have next := countAt_step rs hz hs prev hc hv (by linarith : v-s+s ≤ v)
        (k := (supportCost s (v-s) j*(s+2)+1)/v)
        (by rw [div_mul_cancel₀ _ hv.ne']) pos
      rcases le_total (wheelCost v) ((supportCost s (v-s) j*(s+2)+1)/v) with h | h
      · rw [min_eq_left h]
        exact (wheelCost_sound z v).2
      · rwa [min_eq_right h]
    · exact ⟨by norm_num, countAt_base z v⟩

end LegendreP2.Proofs.H27a
