import LegendreP2.Skeleton.BandsLedger

/-! S5 ASSEMBLY §§1,4 and V7 certificate_audit. The charge on the half-open
outer prime band splits at every internal boundary. Summing the selected
block inequalities pays each block's oscillation once. -/

namespace LegendreP2.Proofs.G22
open LegendreP2.Skeleton

private theorem outerDebit_self (r : BandRow) (n : ℕ) (a : ℚ) :
    outerDebit r n a a = 0 := by
  have h (q : ℕ) : ¬ (r.cut n a ≤ (q : ℝ) ∧ (q : ℝ) < r.cut n a) :=
    fun hq => (not_lt_of_ge hq.1) hq.2
  simp [outerDebit, weightedTotal, primeBand, h]

private theorem outerDebit_split (r : BandRow) (n : ℕ) {a b c : ℚ}
    (hd : 1 < (r.kernel n).D) (hab : a ≤ b) (hbc : b ≤ c) :
    outerDebit r n a c = outerDebit r n a b + outerDebit r n b c := by
  have h₁ : r.cut n a ≤ r.cut n b :=
    Real.rpow_le_rpow_of_exponent_le hd.le (Rat.cast_le.mpr hab)
  have h₂ : r.cut n b ≤ r.cut n c :=
    Real.rpow_le_rpow_of_exponent_le hd.le (Rat.cast_le.mpr hbc)
  unfold outerDebit weightedTotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_add]
  congr 1
  simp only [primeBand, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hlo : r.cut n a ≤ (q : ℝ)
  · by_cases hmid : r.cut n b ≤ (q : ℝ)
    · simp [hlo, hmid, not_lt_of_ge hmid]
    · have hq := lt_of_not_ge hmid
      simp [hlo, hmid, hq, hq.trans_le h₂]
  · have hmid : ¬ r.cut n b ≤ (q : ℝ) := fun hq => hlo (h₁.trans hq)
    simp [hlo, hmid]

private theorem blocksFit_le {l : List OuterBlock} {a c : ℚ}
    (hf : blocksFit a l c = true) : a ≤ c := by
  induction l generalizing a with
  | nil =>
    exact (of_decide_eq_true hf : a = c).le
  | cons s ss ih =>
    simp only [blocksFit, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.1.1.2.1.le.trans (ih hf.2)

private theorem combineBlocks (r : BandRow) (n : ℕ) (hbase : 1 < (r.kernel n).D)
    (l : List OuterBlock) (a c : ℚ) (hf : blocksFit a l c = true)
    (hb : ∀ s ∈ l, s.Sound r n) :
    outerDebit r n a c ≤ r.unitMass n *
      (((l.flatMap OuterBlock.steps).map (stepCost r n)).sum +
        ((l.map OuterBlock.oscillation).sum : ℚ)) := by
  induction l generalizing a with
  | nil =>
    have he : a = c := of_decide_eq_true hf
    simp [he, outerDebit_self]
  | cons s ss ih =>
    simp only [blocksFit, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨rfl, hlt, _⟩, _⟩, htail⟩ := hf
    rw [outerDebit_split r n hbase hlt.le (blocksFit_le htail)]
    have hhead := hb s (by simp)
    unfold OuterBlock.Sound at hhead
    have hrest := ih s.hi htail (fun t ht => hb t (List.mem_cons_of_mem _ ht))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, Rat.cast_add]
    linarith only [hhead, hrest]

theorem combineOuter (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hbase : 1 < (r.kernel n).D) (hf : blocksFit r.b p.blocks r.U = true)
    (hb : ∀ s ∈ p.blocks, s.Sound r n) :
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n *
      (((p.blocks.flatMap OuterBlock.steps).map (stepCost r n)).sum +
        ((p.blocks.map OuterBlock.oscillation).sum : ℚ)) := by
  exact combineBlocks r n hbase p.blocks r.b r.U hf hb

end LegendreP2.Proofs.G22
