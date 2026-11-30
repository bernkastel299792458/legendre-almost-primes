import LegendreP2.Proofs.G25.Knots
import LegendreP2.Proofs.G25.DataCodec

/-! S9 audit9 §2. A row's leftmost exponent controls the analytic tiers at
every subsequent knot. The encoded prices below log cutoff 7 are independent
finite tasks. Both endpoint and width prices apply uniformly over the row. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

private theorem blockEdges {a z : ℚ} {bs : List OuterBlock}
    (h : blocksFit a bs z = true) :
    a ≤ z ∧ ∀ b ∈ bs, a ≤ b.lo ∧ b.lo < b.hi := by
  induction bs generalizing a with
  | nil => simp [blocksFit] at h; simp [h]
  | cons b bs ih =>
    simp only [blocksFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hlt, _⟩, _⟩, htail⟩ := h
    obtain ⟨hz, hm⟩ := ih htail
    refine ⟨hlt.le.trans hz, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_rfl, hlt⟩
    · exact ⟨hlt.le.trans (hm x hx).1, (hm x hx).2⟩

/-- At a low knot the only additional data-dependent statement is a uniform
strict-prefix fee above a fixed minimum cutoff. -/
def SmallCutFee (t err : ℚ) : Prop :=
  ∀ x : ℝ, Real.exp t ≤ x → knotOK x err

def PackedRow.smallFees (p : PackedRow) (r : BandRow) : Prop :=
  (∀ c ∈ p.codes, let e := cellLo p.grid c; let t := r.lo*r.tau*e
    t < 7 → SmallCutFee t ((smallFee c:ℚ)/ledgerScale)) ∧
  (let t := r.lo*r.tau*r.U; t < 7 → SmallCutFee t ((p.smallLast:ℚ)/ledgerScale))

theorem PackedRow.knots_of_fees (pe : LegendreInputs.PrimeEstimates)
    (p : PackedRow) (r : BandRow) (htau : 0 ≤ r.tau) (hb : 0 < r.b)
    (hfit : blocksFit r.b (p.receipt r).blocks r.U = true)
    (small : p.smallFees r) (n : ℕ) (hc : r.Contains (logX n)) :
    (p.receipt r).Knots r n := by
  obtain ⟨hU, hm⟩ := blockEdges hfit
  have pay (e : ℚ) (he : 0 ≤ e) (k : ℕ)
      (hs : r.lo*r.tau*e < 7 → SmallCutFee (r.lo*r.tau*e) ((k:ℚ)/ledgerScale)) :
      knotOK (r.cut n e) (endpointError r e k) := by
    simp only [endpointError]
    split_ifs with H
    · exact knotTierError_sound pe r n hc htau e he H
    · apply hs (lt_of_not_ge H) (r.cut n e)
      rw [cut_exponential, Real.exp_le_exp]
      simpa only [cut_exponential, Real.log_exp] using log_cut_lower r n hc htau e he
  constructor
  · intro s hs
    obtain ⟨b, hbmem, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨bl, bh⟩ := hm b hbmem
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hbmem
    change s ∈ [stepOfCode r p.grid c] at hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨pay _ (hb.le.trans bl) _ (small.1 c hmem),
      knotLogUpper_sound _ _ (hb.trans_le bl) bh.le⟩
  · exact pay _ (hb.le.trans hU) _ small.2

theorem PackedRow.smallFees_of_high (p : PackedRow) (r : BandRow)
    (ht : 7 ≤ r.lo*r.tau*r.b) (hmul : 0 ≤ r.lo*r.tau)
    (hfit : blocksFit r.b (p.receipt r).blocks r.U = true) : p.smallFees r := by
  obtain ⟨hU, hm⟩ := blockEdges hfit
  constructor
  · intro c hc
    have hbc : blockOfCode r p.grid c ∈ (p.receipt r).blocks := List.mem_map_of_mem hc
    have h := ht.trans (mul_le_mul_of_nonneg_left (hm _ hbc).1 hmul)
    exact fun he => False.elim (not_lt_of_ge h he)
  · exact fun he => False.elim (not_lt_of_ge (ht.trans (mul_le_mul_of_nonneg_left hU hmul)) he)

end LegendreP2.Proofs.G25
