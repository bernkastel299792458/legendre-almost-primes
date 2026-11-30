import LegendreP2.Proofs.G27.TightData
import LegendreP2.Interval.Log

/-! [339,340], S5 ASSEMBLY §4. A signed Abel checker with rational
directed rounding after each local area and shared endpoint charge.
Negative heights give lower bounds using the same checker. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Interval

def tightKnotErr (a : ℚ) : ℚ :=
  let x := (13/25 * 339) * a
  (if 23 ≤ x then 21/100 else 1) / x^3

def tightRoundUp (x : ℚ) : ℚ := (⌈x * 10^25⌉ : ℤ) / (10^25 : ℚ)

theorem tightRoundUp_ge (x : ℚ) : x ≤ tightRoundUp x :=
  (le_div_iff₀ (by norm_num : (0:ℚ) < 10^25)).2 (Int.le_ceil _)

def tightLogBox (q : ℚ) : Box :=
  (logBox 6 ⟨q,q⟩).getD ⟨0,0⟩

theorem tightLogBox_sound {q : ℚ} (hq : 0 < q) : Real.log (q : ℝ) ∈ tightLogBox q := by
  have hs : (logBox 6 ⟨q,q⟩).isSome := by simp [logBox, hq]
  apply logBox_sound (I := ⟨q,q⟩) (show (q : ℝ) ∈ (⟨q,q⟩ : Box) from ⟨le_rfl, le_rfl⟩)
    (prec := 6)
  cases h : logBox 6 ⟨q,q⟩ <;> simp_all [tightLogBox]

def tightArea (a b h : ℚ) : ℚ :=
  let box := tightLogBox (b/a)
  h * (if 0 ≤ h then box.hi else box.lo)

private theorem area_ge {a b : ℚ} (h : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (h : ℝ) * (Real.log (b : ℝ) - Real.log (a : ℝ)) ≤ (tightArea a b h : ℚ) := by
  have hl := tightLogBox_sound (div_pos hb ha)
  rw [Rat.cast_div, Real.log_div (ne_of_gt (Rat.cast_pos.mpr hb))
    (ne_of_gt (Rat.cast_pos.mpr ha))] at hl
  by_cases hh : 0 ≤ h
  · simpa only [tightArea, ite_eq_left hh, Rat.cast_mul] using
      mul_le_mul_of_nonneg_left hl.2 (Rat.cast_nonneg.mpr hh)
  · simpa only [tightArea, ite_eq_right hh, Rat.cast_mul] using
      mul_le_mul_of_nonpos_left hl.1 (Rat.cast_nonpos.mpr (le_of_not_ge hh))

def tightAbelCap {N : ℕ} (height : TightCell N → ℚ) (a prev : ℚ) :
    List (TightCell N) → ℚ
  | [] => tightRoundUp (|prev| * tightKnotErr a)
  | s :: rest => tightRoundUp (tightArea a s.hi (height s) +
      |prev - height s| * tightKnotErr a) + tightAbelCap height s.hi (height s) rest

def tightOrdered {N : ℕ} (a : ℚ) : List (TightCell N) → Bool
  | [] => true
  | s :: rest => decide (a < s.hi) && tightOrdered s.hi rest

noncomputable def tightHSum {N : ℕ} (H : ℚ → ℝ) (w : TightCell N → ℚ) (a : ℚ) :
    List (TightCell N) → ℝ
  | [] => 0
  | s :: rest => (w s : ℝ) * (H s.hi - H a) + tightHSum H w s.hi rest

private theorem mul_error {x e : ℝ} (h : |x| ≤ e) (t : ℚ) :
    (t : ℝ) * x ≤ ((|t| : ℚ) : ℝ) * e := by
  rw [Rat.cast_abs]
  calc
    _ ≤ |(t : ℝ) * x| := le_abs_self _
    _ = |(t : ℝ)| * |x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem tightAbel_sound {N : ℕ} (H : ℚ → ℝ) (M : ℝ) (w : TightCell N → ℚ)
    (he : ∀ a : ℚ, 7/100 ≤ a → |H a - Real.log (a : ℝ) - M| ≤ (tightKnotErr a : ℝ))
    (a prev : ℚ) (cs : List (TightCell N)) (ha : 7/100 ≤ a)
    (hc : tightOrdered a cs = true) :
    tightHSum H w a cs + (prev : ℝ) * (H a - Real.log (a : ℝ) - M) ≤
      (tightAbelCap w a prev cs : ℝ) := by
  induction cs generalizing a prev with
  | nil =>
    simpa [tightHSum, tightAbelCap] using (mul_error (he a ha) prev).trans
      (Rat.cast_le (K := ℝ) |>.mpr (tightRoundUp_ge (|prev| * tightKnotErr a)) |>
        (by simpa only [Rat.cast_mul] using ·))
  | cons s cs ih =>
    obtain ⟨hlt, hr⟩ : a < s.hi ∧ tightOrdered s.hi cs = true := by simpa [tightOrdered] using hc
    have ht := ih s.hi (w s) (ha.trans hlt.le) hr
    have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha
    have harea := area_ge (w s) hpos (hpos.trans hlt)
    have hj := mul_error (he a ha) (prev-w s)
    rw [Rat.cast_sub] at hj
    have round := Rat.cast_le (K := ℝ) |>.mpr
      (tightRoundUp_ge (tightArea a s.hi (w s) + |prev - w s| * tightKnotErr a))
    rw [Rat.cast_add, Rat.cast_mul] at round
    simp only [tightHSum, tightAbelCap, Rat.cast_add]
    linarith only [ht, harea, hj, round]

end LegendreP2.Proofs.G27
