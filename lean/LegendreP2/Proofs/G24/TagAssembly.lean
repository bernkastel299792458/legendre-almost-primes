import LegendreP2.Proofs.G24.TagPaymentDefs
import LegendreP2.Proofs.G24.ValidKernel

/-! S9 PROOF §§5–6. L6, the frozen bad-square debit of every all-tag row.
The closed rational certificate uses the selected square cutoff on each cell.
The fifteen finite rows use a reciprocal-square upper bound after 16384. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton

theorem tagPayments_of_parts
    (small : (lowRows.zip smallTagPlans).all tagRowPaid = true)
    (finite : ((lowRows.drop 16).zip finiteTagPlans).all tagRowPaid = true) :
    tagPaymentsOK = true := by
  have rows : tagRowPlans =
      (lowRows.zip smallTagPlans) ++ ((lowRows.drop 16).zip finiteTagPlans) := rfl
  simp only [tagPaymentsOK, rows, List.all_append, small, finite, Bool.and_self]

private theorem cell_bad_bound (split : type_of% LegendreP2.Skeleton.squareSplit_sound)
    (s : LowRow) (hs : s ∈ lowRows) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) (c : TagCell) (b : ℚ) (hb : 0 ≤ b)
    (setup : c.setup s.band = true) (paid : c.Paid s.band b)
    (hlo : (c.lo : ℝ) ≤ logX n) (hhi : logX n ≤ (c.hi : ℝ)) :
    badTotal n s.band.delta (s.band.kernel n) ≤ s.band.unitMass n * b := by
  have adm := (lowTableChecks s hs).1
  obtain ⟨geom, wheel⟩ := of_decide_eq_true setup
  obtain ⟨hm,hM,hz,he,hmin,hmax⟩ := c.geometry_sound s.band n hn adm geom hlo hhi
  let r := s.band
  have hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2 := by
    refine ⟨Rat.cast_nonneg.mpr adm.2.2.2.1, ?_⟩
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr adm.2.2.2.2.1
  have bw := split LegendreP2.Proofs.G24.wheelCap_sound n c.M c.T hn geom.2.1
    (r.kernel n) (validKernel_of_row s hs n hc)
    (fun p hp => (Nat.cast_le.mpr (wheel p hp)).trans_lt hz) r.delta hδ
  have sum_bound := c.frozen_bound r n geom.2.1 hM hz he hmin
  apply (bw.trans (sum_bound.trans (Rat.cast_le.mpr (c.charge_bound r)))).trans
  have hq : 0 ≤ c.primeCharge r c.T + c.quotientCharge r := by
    unfold TagCell.primeCharge TagCell.quotientCharge
    exact add_nonneg (Finset.sum_nonneg (fun p _ =>
      mul_nonneg (Nat.cast_nonneg _) (c.price_nonneg r p)))
      (Finset.sum_nonneg (fun j _ => c.price_nonneg r j.minFac))
  have chargepos : 0 ≤ (c.charge r : ℝ) := Rat.cast_nonneg.mpr (hq.trans (c.charge_bound r))
  have ell := ((Rat.cast_pos (K := ℝ)).mpr he).trans_le hmin
  have price := (Rat.cast_le (K := ℝ)).mpr paid
  have hlogD : Real.log (r.kernel n).D = (r.tau : ℝ)*logX n := Real.log_exp _
  change (c.charge r : ℝ) ≤ (1 - (r.delta : ℝ))*(2*n)/((r.tau : ℝ)*logX n) * b
  rw [← hlogD, div_mul_eq_mul_div, le_div_iff₀ ell]
  rw [Rat.cast_mul] at price
  apply (mul_le_mul_of_nonneg_left hmax chargepos).trans
  apply price.trans
  push_cast
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num))
      (by linarith [hδ.2])) (Rat.cast_nonneg.mpr hb)

theorem allTagBadCap_of_payments (split : type_of% squareSplit_sound)
    (payments : tagPaymentsOK = true)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    badTotal n s.band.delta (s.band.kernel n) ≤ s.band.unitMass n * b := by
  have hcov := List.all_eq_true.mp tagCover_checked s hs
  simp only [hf, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov
  obtain ⟨hb, ⟨t, cs⟩, hpair, heq, hchain⟩ := hcov
  change s = t at heq
  subst t
  have hset := List.all_eq_true.mp tagSetup_checked (s,cs) hpair
  have hpay := List.all_eq_true.mp payments (s,cs) hpair
  simp only [tagRowPaid,hf] at hpay
  obtain ⟨cr,hcr,hcm⟩ := chainCovers hchain (logX n) hc.1 hc.2
  obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hcr
  exact cell_bad_bound split s hs n hn hc c b hb (List.all_eq_true.mp hset c hc')
    (of_decide_eq_true (List.all_eq_true.mp hpay c hc')) hcm.1
    (hcm.2 c.hi (by simp [TagCell.Band]))

end LegendreP2.Proofs.G24
