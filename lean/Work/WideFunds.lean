import OddFinal
namespace K1Next.Wide
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section

/-- A real upper bound for the whole outer debit needs only to beat the actual
positive receipt. This lets alternative proofs use the grant of the original row. -/
theorem goodFromDebit (r : BandRow) (ha : r.Admissible) (hd : r.DegreeOK)
    (positive : ∃ p : PositiveReceipt, PositiveRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (bound : outerDebit r n r.b r.U < r.unitMass n * (r.grant : ℝ)) : Good n := by
  obtain ⟨hk, he, hm⟩ := G21.band_geometry r n hn hc ha hd
  obtain ⟨p, register⟩ := positive
  obtain ⟨checked, sound⟩ := upperPositiveReceipts r p register
  have pos := p.bound r n checked (sound n hn hc) hm.le
  apply Assembly.witness_of_score n r.delta (r.kernel n) hk he
  change negativeTotal n r.delta (r.kernel n) < r.unitMass n * (r.grant : ℝ) at bound
  unfold windowScore
  linarith only [pos, bound]

/-- Endpoint splitting keeps the actual mark charge evaluated for the original row. -/
theorem splitDebit (r : BandRow) (n : ℕ) {a b c : ℚ}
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

/-- A suffix receipt can start at any exponent. Its oscillations and Abel
endpoint errors are charged once, without suballocating the complementary prefix. -/
theorem suffixBound (p : NegativeReceipt) (r : BandRow) (n : ℕ) (e : ℚ)
    (hbase : 1 < (r.kernel n).D) (hm : 0 ≤ r.unitMass n)
    (fit : blocksFit e p.blocks r.U = true) (last : 0 ≤ p.lastError)
    (knots : p.Knots r n) (blocks : ∀ b ∈ p.blocks, b.Sound r n) :
    outerDebit r n e r.U ≤ r.unitMass n * (p.amount : ℝ) := by
  let tail := {r with b := e}
  have pay := G22.combineOuter p tail n hbase fit blocks
  have abel := G22.freezeAbel p tail n hbase fit last knots
  unfold NegativeReceipt.amount
  rw [Rat.cast_add]
  apply pay.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_left abel _) hm

/-- Discharge the row from one aggregate estimate on its dense prefix plus
a separately certified suffix. The intermediate amounts may cross the old cost. -/
theorem goodFromPrefix (r : BandRow) (ha : r.Admissible) (hd : r.DegreeOK)
    (positive : ∃ p : PositiveReceipt, PositiveRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (e : ℚ)
    (lo : r.b ≤ e) (hi : e ≤ r.U) (receipt : NegativeReceipt)
    (fit : blocksFit e receipt.blocks r.U = true) (last : 0 ≤ receipt.lastError)
    (knots : receipt.Knots r n) (blocks : ∀ b ∈ receipt.blocks, b.Sound r n)
    (head : outerDebit r n r.b e < r.unitMass n * ((r.grant : ℝ) - receipt.amount)) : Good n := by
  obtain ⟨hk, _, hm⟩ := G21.band_geometry r n hn hc ha hd
  apply goodFromDebit r ha hd positive n hn hc
  rw [splitDebit r n hk.base lo hi]
  have suffix := suffixBound receipt r n e hk.base hm.le fit last knots blocks
  linarith only [head, suffix]

#print axioms goodFromDebit
#print axioms suffixBound
#print axioms goodFromPrefix
end
end K1Next.Wide
