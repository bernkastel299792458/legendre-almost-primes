import LegendreP2.Skeleton.BandsLedger

/-! S5 ASSEMBLY §4 and V6 certificate_audit §3. We sum the strict-prefix
errors with their signed coefficients before taking absolute values at the
knots, including the two exterior endpoints. -/

namespace LegendreP2.Proofs.G22
open LegendreP2.Skeleton

private theorem stepsFit_append {xs ys : List AbelStep} {a b c : ℚ}
    (hx : stepsFit a xs b = true) (hy : stepsFit b ys c = true) :
    stepsFit a (xs ++ ys) c = true := by
  induction xs generalizing a with
  | nil =>
    have he : a = b := of_decide_eq_true hx
    simpa only [List.nil_append, he] using hy
  | cons s ss ih =>
    simp only [stepsFit, Bool.and_eq_true] at hx
    simpa only [List.cons_append, stepsFit, Bool.and_eq_true] using And.intro hx.1 (ih hx.2)

private theorem stepsFit_flat {xs : List OuterBlock} {a b : ℚ}
    (h : blocksFit a xs b = true) :
    stepsFit a (xs.flatMap OuterBlock.steps) b = true := by
  induction xs generalizing a with
  | nil => exact h
  | cons s ss ih =>
    simp only [blocksFit, Bool.and_eq_true] at h
    exact stepsFit_append h.1.2 (ih h.2)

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

/-- Carry the incoming height times the left endpoint error. In the tail
the new incoming height is the head's height, so the shared endpoint
contributes just the signed jump. -/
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

theorem freezeAbel (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hbase : 1 < (r.kernel n).D) (hf : blocksFit r.b p.blocks r.U = true)
    (hr : 0 ≤ p.lastError) (hk : p.Knots r n) :
    ((p.blocks.flatMap OuterBlock.steps).map (stepCost r n)).sum ≤
      (abelCharge p.lastError 0 (p.blocks.flatMap OuterBlock.steps) : ℝ) := by
  simpa only [Rat.cast_zero, zero_mul, add_zero] using
    boundSteps r n hbase _ r.b r.U 0 p.lastError (stepsFit_flat hf) hk.1 hk.2

end LegendreP2.Proofs.G22
