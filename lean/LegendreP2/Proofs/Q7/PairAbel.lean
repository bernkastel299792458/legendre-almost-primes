import LegendreP2.Proofs.G25.Knots
import LegendreP2.Proofs.G22.T2b

/-! Q7 · Abel summation of a per-prime charge over a band of exterior "pair" primes.

The pair fee of one q-block is a sum over primes `p ∈ [D^a, D^cut)` of a nonnegative charge
`f p ≤ hᵢ/p` (`hᵢ` the height of the Abel cell containing `p`).  Exactly as the outer ledger
(S5 ASSEMBLY §4, G22.freezeAbel), the step function is summed against the prime-reciprocal prefix
`Hleft` and the prefix errors are paid at the knots by the PrimeEstimates tiers:

  `Σ_{p ∈ P} f p ≤ abelCharge (knotTierError(lo·τ·e_N)) 0 steps`

for any list of steps fitting `[e₀, e_N]` whose knot errors and log caps are the G25 formulas
`knotTierError (lo·τ·e)` and `knotLogUpper lo hi` (rational, computed by the checker).
`boundSteps` is G22's (private) Abel bound, reproduced verbatim. -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton Finset
noncomputable section

/-- Primes of the half-open band `[D^a, D^b)` at row `r`, window `n`. -/
def primeBandRow (r : BandRow) (n : ℕ) (a b : ℚ) : Finset ℕ :=
  (LegendreInputs.primesLT (r.cut n b)).filter fun p => r.cut n a ≤ (p:ℝ)

theorem mem_primeBandRow {r : BandRow} {n : ℕ} {a b : ℚ} {p : ℕ} :
    p ∈ primeBandRow r n a b ↔ p.Prime ∧ r.cut n a ≤ (p:ℝ) ∧ (p:ℝ) < r.cut n b := by
  simp only [primeBandRow, LegendreInputs.primesLT, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

theorem cut_mono (r : BandRow) (n : ℕ) (hbase : 1 < (r.kernel n).D) {a b : ℚ} (h : a ≤ b) :
    r.cut n a ≤ r.cut n b :=
  Real.rpow_le_rpow_of_exponent_le hbase.le (by exact_mod_cast h)

theorem band_recip (r : BandRow) (n : ℕ) (hbase : 1 < (r.kernel n).D) {a b : ℚ} (h : a ≤ b) :
    ∑ p ∈ primeBandRow r n a b, (p:ℝ)⁻¹ =
      LegendreInputs.Hleft (r.cut n b) - LegendreInputs.Hleft (r.cut n a) := by
  classical
  have hab := cut_mono r n hbase h
  have low : (LegendreInputs.primesLT (r.cut n b)).filter (fun p : ℕ => ¬ r.cut n a ≤ (p:ℝ)) =
      LegendreInputs.primesLT (r.cut n a) := by
    ext p
    simp only [LegendreInputs.primesLT, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil, not_le]
    constructor
    · rintro ⟨⟨_, hp⟩, hl⟩; exact ⟨hl, hp⟩
    · rintro ⟨hl, hp⟩; exact ⟨⟨hl.trans_le hab, hp⟩, hl⟩
  have split := sum_filter_add_sum_filter_not (LegendreInputs.primesLT (r.cut n b))
    (fun p : ℕ => r.cut n a ≤ (p:ℝ)) (fun p : ℕ => (p:ℝ)⁻¹)
  rw [low] at split
  unfold LegendreInputs.Hleft primeBandRow
  linarith only [split]

theorem stepsFit_le {a b : ℚ} {xs : List AbelStep} (h : stepsFit a xs b = true) : a ≤ b := by
  induction xs generalizing a with
  | nil => exact (of_decide_eq_true h).le
  | cons s ss ih =>
    simp only [stepsFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _, hlt, _, _⟩, hf⟩ := h
    exact hlt.le.trans (ih hf)

/-- The band sum of a cellwise bounded nonnegative charge is at most the Stieltjes step sum. -/
theorem band_le_steps (r : BandRow) (n : ℕ) (hbase : 1 < (r.kernel n).D) (f : ℕ → ℝ)
    (hf0 : ∀ p, 0 ≤ f p) (xs : List AbelStep) (a b : ℚ) (hfit : stepsFit a xs b = true)
    (hf : ∀ s ∈ xs, ∀ p : ℕ, p.Prime → r.cut n s.lo ≤ (p:ℝ) → (p:ℝ) < r.cut n s.hi →
      f p ≤ s.height / p) :
    ∑ p ∈ primeBandRow r n a b, f p ≤ (xs.map (stepCost r n)).sum := by
  classical
  induction xs generalizing a with
  | nil =>
    have he : a = b := of_decide_eq_true hfit
    subst he
    have : primeBandRow r n a a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_, h1, h2⟩ := mem_primeBandRow.mp hp
      exact (lt_irrefl _ (h1.trans_lt h2))
    simp [this]
  | cons s ss ih =>
    have hfit' := hfit
    simp only [stepsFit, Bool.and_eq_true, decide_eq_true_eq] at hfit'
    obtain ⟨⟨rfl, _, hlt, hh, _⟩, htail⟩ := hfit'
    have hsb := stepsFit_le htail
    have sub : primeBandRow r n s.lo b ⊆ primeBandRow r n s.lo s.hi ∪ primeBandRow r n s.hi b := by
      intro p hp
      obtain ⟨pp, h1, h2⟩ := mem_primeBandRow.mp hp
      rcases lt_or_ge (p:ℝ) (r.cut n s.hi) with h | h
      · exact mem_union_left _ (mem_primeBandRow.mpr ⟨pp, h1, h⟩)
      · exact mem_union_right _ (mem_primeBandRow.mpr ⟨pp, h, h2⟩)
    have first : ∑ p ∈ primeBandRow r n s.lo s.hi, f p ≤ stepCost r n s := by
      calc _ ≤ ∑ p ∈ primeBandRow r n s.lo s.hi, (s.height:ℝ) * (p:ℝ)⁻¹ := by
            apply sum_le_sum
            intro p hp
            obtain ⟨pp, h1, h2⟩ := mem_primeBandRow.mp hp
            simpa only [div_eq_mul_inv] using hf s (by simp) p pp h1 h2
        _ = stepCost r n s := by
            rw [← mul_sum, band_recip r n hbase hlt.le]
            rfl
    have rest := ih s.hi htail (fun t ht => hf t (List.mem_cons_of_mem _ ht))
    have union := sum_union_inter (s₁ := primeBandRow r n s.lo s.hi) (s₂ := primeBandRow r n s.hi b)
      (f := f)
    have inter0 : 0 ≤ ∑ p ∈ primeBandRow r n s.lo s.hi ∩ primeBandRow r n s.hi b, f p :=
      sum_nonneg fun p _ => hf0 p
    have mono := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => hf0 p)
    simp only [List.map_cons, List.sum_cons]
    linarith only [mono, union, inter0, first, rest]

/-! G22 `T2b` (private there): the Abel bound of a step sum by its frozen charge. -/

private noncomputable def prefixError (r : BandRow) (n : ℕ) (e : ℚ) : ℝ :=
  LegendreInputs.Hleft (r.cut n e) - Real.log (Real.log (r.cut n e)) -
    LegendreInputs.mertensConstant

private theorem prefix_diff (r : BandRow) (n : ℕ) (hbase : 1 < (r.kernel n).D)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    LegendreInputs.Hleft (r.cut n b) - LegendreInputs.Hleft (r.cut n a) =
      Real.log ((b : ℝ) / a) + prefixError r n b - prefixError r n a := by
  have ha' : (a : ℝ) ≠ 0 := ne_of_gt (Rat.cast_pos.mpr ha)
  have hb' : (b : ℝ) ≠ 0 := ne_of_gt (Rat.cast_pos.mpr hb)
  have hD : 0 < (r.kernel n).D := zero_lt_one.trans hbase
  have hl := (Real.log_pos hbase).ne'
  simp only [prefixError, BandRow.cut, Real.log_rpow hD,
    Real.log_mul ha' hl, Real.log_mul hb' hl, Real.log_div hb' ha']
  ring

private theorem signed_error_le (c : ℝ) {x e : ℝ} (hx : |x| ≤ e) :
    c * x ≤ |c| * e := calc
  c * x ≤ |c * x| := le_abs_self _
  _ = |c| * |x| := abs_mul _ _
  _ ≤ |c| * e := mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private theorem boundSteps (r : BandRow) (n : ℕ) (hbase : 1 < (r.kernel n).D)
    (xs : List AbelStep) (a b prev lastError : ℚ)
    (hf : stepsFit a xs b = true)
    (hk : ∀ s ∈ xs, knotOK (r.cut n s.lo) s.errLo ∧
      Real.log ((s.hi : ℝ) / s.lo) ≤ s.logUpper)
    (hend : knotOK (r.cut n b) lastError) :
    (xs.map (stepCost r n)).sum + (prev : ℝ) * prefixError r n a ≤
      (abelCharge lastError prev xs : ℝ) := by
  induction xs generalizing a prev with
  | nil =>
    have he : a = b := of_decide_eq_true hf
    simpa only [he, List.map_nil, List.sum_nil, zero_add, abelCharge,
      Rat.cast_mul, Rat.cast_abs] using
        signed_error_le (prev : ℝ) (show |prefixError r n b| ≤ (lastError : ℝ) from hend)
  | cons s ss ih =>
    simp only [stepsFit, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨rfl, ha, hab, hh, _⟩, hfit⟩ := hf
    obtain ⟨hkn, hlog⟩ := hk s (by simp)
    have htail := ih s.hi s.height hfit (fun t ht => hk t (List.mem_cons_of_mem _ ht))
    have hjump := signed_error_le ((prev : ℝ) - s.height)
      (show |prefixError r n s.lo| ≤ (s.errLo : ℝ) from hkn)
    rw [abs_sub_comm] at hjump
    have hmain := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ (s.height : ℝ) by exact_mod_cast hh)
    simp only [List.map_cons, List.sum_cons, stepCost, abelCharge, Rat.cast_mul,
      Rat.cast_add, Rat.cast_sub, Rat.cast_abs, prefix_diff r n hbase ha (ha.trans hab)]
    linarith only [hjump, hmain, htail]

/-- Knot data generated by formula (what the pair checker writes into every step). -/
def knotStep (r : BandRow) (s : AbelStep) : Bool :=
  decide (7 ≤ r.lo*r.tau*s.lo ∧ s.errLo = G25.knotTierError (r.lo*r.tau*s.lo) ∧
    s.logUpper = G25.knotLogUpper s.lo s.hi)

theorem stepsFit_mem {a b : ℚ} {xs : List AbelStep} (h : stepsFit a xs b = true)
    {s : AbelStep} (hs : s ∈ xs) : 0 < s.lo ∧ s.lo < s.hi := by
  induction xs generalizing a with
  | nil => simp at hs
  | cons t ts ih =>
    simp only [stepsFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ha, hab, _, _⟩, hft⟩ := h
    rcases List.mem_cons.mp hs with rfl | h
    · exact ⟨ha, hab⟩
    · exact ih hft h

/-- **Pair Abel bound.** A nonnegative per-prime charge, bounded on every step of a fitting list
by `height/p`, sums over any set of primes of the band `[D^{e₀}, D^{e_N})` to at most the
step list's Abel charge with the formula knot errors. -/
theorem pairAbel (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n : ℕ)
    (hc : r.Contains (logX n)) (htau : 0 ≤ r.tau) (hbase : 1 < (r.kernel n).D)
    (xs : List AbelStep) (e0 eN : ℚ) (he0 : 0 < e0) (hfit : stepsFit e0 xs eN = true)
    (hk : xs.all (knotStep r) = true) (hend : 7 ≤ r.lo*r.tau*eN)
    (f : ℕ → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (hf : ∀ s ∈ xs, ∀ p : ℕ, p.Prime → r.cut n s.lo ≤ (p:ℝ) → (p:ℝ) < r.cut n s.hi →
      f p ≤ s.height / p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ r.cut n e0 ≤ (p:ℝ) ∧ (p:ℝ) < r.cut n eN) :
    ∑ p ∈ P, f p ≤ (abelCharge (G25.knotTierError (r.lo*r.tau*eN)) 0 xs : ℝ) := by
  have sub : P ⊆ primeBandRow r n e0 eN := fun p hp => mem_primeBandRow.mpr (hP p hp)
  have h1 := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => hf0 p)
  have h2 := band_le_steps r n hbase f hf0 xs e0 eN hfit hf
  have hknots : ∀ s ∈ xs, knotOK (r.cut n s.lo) s.errLo ∧
      Real.log ((s.hi : ℝ) / s.lo) ≤ s.logUpper := by
    intro s hs
    obtain ⟨h7, herr, hlog⟩ := of_decide_eq_true (List.all_eq_true.mp hk s hs)
    obtain ⟨hlo, hlh⟩ := stepsFit_mem hfit hs
    refine ⟨herr ▸ G25.knotTierError_sound pe r n hc htau s.lo hlo.le h7, ?_⟩
    rw [hlog]
    exact G25.knotLogUpper_sound s.lo s.hi hlo hlh.le
  have heN : 0 ≤ eN := he0.le.trans (stepsFit_le hfit)
  have hendK := G25.knotTierError_sound pe r n hc htau eN heN hend
  have h3 := boundSteps r n hbase xs e0 eN 0 _ hfit hknots hendK
  simp only [Rat.cast_zero, zero_mul, add_zero] at h3
  linarith only [h1, h2, h3]

end
end LegendreP2.Proofs.Q7
