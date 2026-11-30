import LegendreP2.Proofs.G27.AbsoluteCells

/-! S7 EXTENSION_PROOF §4 and S5 positive_bplus. Freeze both endpoints of
the marked fine cells on [339,340]. Each true prime uses the Greaves
amplitude at its own left endpoint. The absolute cells use levels at the
fine right endpoint. The Fourier cells use one level per coarse block. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

abbrev MarkedInterval := ℚ × TightCell 15

def markedEntriesFrom : ℚ → List (TightCell 15) → List MarkedInterval
  | _, [] => []
  | a, c :: cs => (a, c) :: markedEntriesFrom c.hi cs

def markedEntries := markedEntriesFrom (7/100) tightMarkedCells

def markedLeft (n p : ℕ) : ℚ → List (TightCell 15) → ℚ
  | a, [] => a
  | a, c :: cs => if (p:ℝ) < tightRow.cut n c.hi then a else markedLeft n p c.hi cs

def markedAt (n p : ℕ) : MarkedInterval :=
  (markedLeft n p (7/100) tightMarkedCells, tightPrice tightMarkedCells n p)

def markedWeight (a : ℚ) : ℚ :=
  min (tightRow.U-tightRow.V) (min (a-tightRow.V) (9*(tightRow.U-1/3)*a^2))

def markedBlockHi (i : Fin 15) : ℚ := min (37/200) ((i.val+9:ℚ)/120)

def markedBlockLo (i : Fin 15) : ℚ := max (7/100) ((i.val+8:ℚ)/120)

def markedBlockTotal (i : Fin 15) : ℚ :=
  if i.val < 3 then 317/678 else if i.val < 7 then 99/200 else if i.val < 9 then 1/2
  else if i.val < 11 then 101/200 else 51/100

def markedLevel (n : ℕ) (T v : ℚ) : ℝ :=
  Real.exp (((T-tightRow.tau*v:ℚ):ℝ) * logX n)

private def gridValid : ℚ → List (TightCell 15) → Bool
  | a, [] => decide (a = 37/200)
  | a, c :: cs =>
    decide (0 ≤ a ∧ a < c.hi ∧ c.hi ≤ markedBlockHi c.group ∧ 0 < markedWeight a ∧
      markedWeight a ≤ markedWeight (markedBlockHi c.group) ∧
      (c.group.val < 3 → markedWeight a * tightAbsoluteRate ≤ tightMoney c.absNum)) &&
      gridValid c.hi cs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem grid_valid : gridValid (7/100) tightMarkedCells = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem markedCoarseEndpoints : markedEntries.all (fun e =>
    decide (markedBlockLo e.2.group ≤ e.1 ∧ e.2.hi ≤ markedBlockHi e.2.group)) = true := by
  decide +kernel

private theorem select_spec (n p : ℕ) (a : ℚ) (cs : List (TightCell 15))
    (ht : gridValid a cs = true) (ha : tightRow.cut n a ≤ p)
    (hu : (p:ℝ) < tightRow.cut n (37/200)) :
    let v := markedLeft n p a cs
    let c := tightPrice cs n p
    (v, c) ∈ markedEntriesFrom a cs ∧ tightRow.cut n v ≤ p ∧ (p:ℝ) < tightRow.cut n c.hi ∧
    0 ≤ v ∧ 0 < markedWeight v ∧ markedWeight v ≤ markedWeight (markedBlockHi c.group) ∧
    (c.group.val < 3 → markedWeight v * tightAbsoluteRate ≤ tightMoney c.absNum) := by
  induction cs generalizing a with
  | nil =>
    have he := of_decide_eq_true (show decide (a = 37/200) = true from ht)
    exact (not_lt_of_ge (he ▸ ha) hu).elim
  | cons c cs ih =>
    simp only [gridValid, Bool.and_eq_true, decide_eq_true_eq] at ht
    by_cases h : (p:ℝ) < tightRow.cut n c.hi
    · simpa [markedLeft, tightPrice, h, markedEntriesFrom] using
        And.intro ha (And.intro h (And.intro ht.1.1 ht.1.2.2.2))
    · obtain ⟨hm, hs⟩ := ih c.hi ht.2 (le_of_not_gt h)
      simpa [markedLeft, tightPrice, h, markedEntriesFrom] using And.intro
        (List.mem_cons_of_mem (a,c) hm) hs

private theorem mark_log_bound (n : ℕ) (hc : tightRow.Contains (logX n)) : 339 ≤ logX n := by
  simpa only [show tightRow.lo = 339 from rfl, Rat.cast_ofNat] using hc.1

theorem markedPrime_between (n p : ℕ) (hp : p ∈ tightMarkedAxis n)
    (hc : tightRow.Contains (logX n)) :
    let i := (tightPrice tightMarkedCells n p).group
    tightRow.cut n (markedBlockLo i) ≤ p ∧ (p:ℝ) < tightRow.cut n (markedBlockHi i) := by
  obtain ⟨hprime, hlo⟩ := mem_filter.mp hp
  have hhi := Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hprime).1
  obtain ⟨hm, hmin, hmax, _⟩ :=
    select_spec n p (7/100) tightMarkedCells grid_valid hlo hhi
  have edge := of_decide_eq_true ((List.all_eq_true.mp markedCoarseEndpoints) _ hm)
  have hL := mark_log_bound n hc
  have hD : 1 ≤ (tightRow.kernel n).D := by
    change 1 ≤ Real.exp ((tightRow.tau:ℝ)*logX n)
    rw [Real.one_le_exp_iff, show tightRow.tau = 13/25 by rfl]
    push_cast
    linarith
  have mono : Monotone (tightRow.cut n) := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le hD (Rat.cast_le.mpr h)
  exact ⟨(mono edge.1).trans hmin,hmax.trans_le (mono edge.2)⟩

theorem markedAboveTwo (n : ℕ) (hc : tightRow.Contains (logX n)) : 2 < (tightRow.kernel n).Z := by
  have hL := mark_log_bound n hc
  change 2 < Real.exp ((tightRow.tau:ℝ)*logX n) ^ (tightRow.b:ℝ)
  rw [← Real.exp_mul, show tightRow.tau = 13/25 by rfl, show tightRow.b = 37/200 by rfl]
  push_cast
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  linarith

theorem markedGrid_at (n p : ℕ) (hc : tightRow.Contains (logX n)) (hp : p ∈ tightMarkedAxis n) :
    let e := markedAt n p
    e ∈ markedEntries ∧ 0 < markedWeight e.1 ∧
      (markedWeight e.1:ℝ) ≤ (tightRow.kernel n).w p ∧
      markedWeight e.1 ≤ markedWeight (markedBlockHi e.2.group) ∧
      (e.2.group.val < 3 → (markedWeight e.1:ℝ) ≤ tightAbsAmp n p) ∧
      (p:ℝ) * markedLevel n (317/678) e.2.hi ≤ tightRootLevel n := by
  let e := markedAt n p
  obtain ⟨hprime, hlo⟩ := mem_filter.mp hp
  have hhi := Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hprime).1
  obtain ⟨hm, hmin, hmax, ha, hpos, hub, hfee⟩ :=
    select_spec n p (7/100) tightMarkedCells grid_valid hlo hhi
  change tightRow.cut n e.1 ≤ (p:ℝ) at hmin
  change (p:ℝ) < tightRow.cut n e.2.hi at hmax
  change 0 ≤ e.1 at ha
  have hL := mark_log_bound n hc
  have hD : 1 < (tightRow.kernel n).D := by
    change 1 < Real.exp ((tightRow.tau:ℝ)*logX n)
    rw [Real.one_lt_exp_iff, show tightRow.tau = 13/25 by rfl]
    push_cast
    linarith
  let t := Real.log p / Real.log (tightRow.kernel n).D
  have ht : (e.1:ℝ) ≤ t := by
    apply (le_div_iff₀ (Real.log_pos hD)).mpr
    simpa only [BandRow.cut, Real.log_rpow (zero_lt_one.trans hD)] using
      Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _) hmin
  have hcU := (Rat.cast_le (K := ℝ)).mpr (show (1/3 : ℚ) ≤ tightRow.U by decide +kernel)
  push_cast at hcU
  have hw : (markedWeight e.1:ℝ) ≤ (tightRow.kernel n).w p := by
    change (markedWeight e.1:ℝ) ≤ min _ (min (t - (tightRow.V:ℝ))
      (((tightRow.curve:ℝ)*9*((tightRow.U:ℝ)-1/3))*t^2))
    rw [show tightRow.curve = 1 by rfl, Rat.cast_one, one_mul]
    simp only [markedWeight, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
    apply min_le_min le_rfl (min_le_min (sub_le_sub_right ht _) ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr ha) ht 2)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hcU))
  refine ⟨hm, hpos, hw, hub, ?_, ?_⟩
  · intro hi
    apply le_min hw
    apply (le_div_iff₀ (Rat.cast_pos.mpr (show 0 < tightAbsoluteRate by decide +kernel))).mpr
    have hq : markedWeight e.1 * tightAbsoluteRate ≤ tightMoney e.2.absNum := hfee hi
    change (markedWeight e.1:ℝ) * (tightAbsoluteRate:ℝ) ≤ (tightMoney e.2.absNum:ℝ)
    rw [← Rat.cast_mul]
    exact (Rat.cast_le (K := ℝ)).mpr hq
  · apply (mul_le_mul_of_nonneg_right hmax.le (Real.exp_pos _).le).trans
    apply le_of_eq
    change Real.exp ((tightRow.tau:ℝ)*logX n) ^ (e.2.hi:ℝ) *
      Real.exp _ = Real.exp _
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    push_cast
    rw [show tightRow.tau = 13/25 by rfl]
    push_cast
    ring

end LegendreP2.Proofs.G27
