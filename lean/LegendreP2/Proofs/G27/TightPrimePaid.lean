import LegendreP2.Proofs.G27.TightPrimeSum
import LegendreP2.Proofs.G27.TightKnots

/-! S7 [339,340], EXTENSION_PROOF §4. The actual strict-prefix sums pay
the root main charge, the marked main grant and the marked absolute charge.
The remaining hypotheses concern the sieve at the base and the signed
window discrepancies on the 34 root and 15 marked coarse cells. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

private theorem steps_eq_hsum {N : ℕ} (n : ℕ) (w : TightCell (N+1) → ℚ)
    (a : ℚ) (cs : List (TightCell (N+1))) :
    tightPrimeSteps n w a cs = tightHSum (tightPrefix n) w a cs := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => rw [tightPrimeSteps,tightHSum,ih]; rfl

private theorem fits_ordered {N : ℕ} {a b : ℚ} {cs : List (TightCell (N+1))}
    (hf : tightFits a cs b = true) : tightOrdered a cs = true := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [tightFits, Bool.and_eq_true] at hf
    simp only [tightOrdered, Bool.and_eq_true]
    exact ⟨hf.1, ih hf.2⟩

private theorem mass_nn (n : ℕ) (hc : tightRow.Contains (logX n)) : 0 ≤ tightRow.unitMass n := by
  have hL : 0 ≤ logX n := by
    have h := hc.1
    rw [show tightRow.lo = 339 by rfl] at h
    exact le_trans (by norm_num) h
  simp only [BandRow.unitMass, show tightRow.tau = 13/25 by rfl, show tightRow.delta = 0 by rfl,
    Rat.cast_zero, sub_zero, one_mul, Rat.cast_div, Rat.cast_ofNat]
  positivity

private theorem weighted_upper {N : ℕ} (pe : LegendreInputs.PrimeEstimates)
    (w : TightCell (N+1) → ℚ) (cs : List (TightCell (N+1))) (a b cap : ℚ)
    (hf : tightFits a cs b = true) (ha : 7/100 ≤ a) (hcap : tightAbelCap w a 0 cs ≤ cap)
    (n : ℕ) (hc : tightRow.Contains (logX n)) :
    (∑ p ∈ axisPrimes (tightRow.cut n a) (tightRow.cut n b),
      tightRow.unitMass n * (w (tightPrice cs n p) : ℝ) / p) ≤ tightRow.unitMass n * (cap : ℝ) := by
  have h := tightAbel_sound (tightPrefix n) (tightCenter n) w (tightKnot_sound pe n hc)
    a 0 cs ha (fits_ordered hf)
  simp only [Rat.cast_zero,zero_mul,add_zero] at h
  rw [← steps_eq_hsum, tightPrimeSteps_eq n w a cs b hf hc] at h
  have hm := mul_le_mul_of_nonneg_left (h.trans (Rat.cast_le.mpr hcap)) (mass_nn n hc)
  simpa only [Finset.mul_sum, mul_div_assoc] using hm

private theorem rootFits : tightFits (131/800) tightRootCells (37/200) = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem markedFits : tightFits (7/100) tightMarkedCells (37/200) = true := by decide +kernel

theorem tightPaidRootMain (pe : LegendreInputs.PrimeEstimates) :
    OnRow tightRow fun n => (∑ p ∈ tightRootAxis n,
      tightIdeal n p (tightPrice tightRootCells n p).mainNum) ≤
        tightRow.unitMass n * (tightMoney tightRootMainCap : ℝ) := by
  intro n _ hc
  exact weighted_upper pe tightRootHeight _ _ _ _ rootFits (by norm_num) tightAbelPrices.1 n hc

theorem tightPaidMarkedMain (pe : LegendreInputs.PrimeEstimates) :
    OnRow tightRow fun n => tightRow.unitMass n * (tightMoney tightMarkedMainFloor : ℝ) ≤
      ∑ p ∈ tightMarkedAxis n, tightIdeal n p (tightPrice tightMarkedCells n p).mainNum := by
  intro n _ hc
  have h := weighted_upper pe tightMarkedNegHeight _ _ _ _ markedFits le_rfl tightAbelPrices.2.1 n hc
  simp only [tightMarkedNegHeight, Rat.cast_neg, mul_neg, neg_div, Finset.sum_neg_distrib,
    neg_le_neg_iff] at h
  exact h

theorem tightPaidMarkedAbs (pe : LegendreInputs.PrimeEstimates) :
    OnRow tightRow fun n => (∑ p ∈ tightMarkedAxis n,
      tightIdeal n p (tightPrice tightMarkedCells n p).absNum) ≤
        tightRow.unitMass n * (tightMoney tightMarkedAbsCap : ℝ) := by
  intro n _ hc
  exact weighted_upper pe tightAbsHeight _ _ _ _ markedFits le_rfl tightAbelPrices.2.2 n hc

structure TightRootRemaining : Prop where
  base : OnRow tightRow fun n => tightRow.unitMass n * (tightBaseNet : ℝ) ≤
    (tightRow.kernel n).W * quotientSift n tightRow.delta 1 (tightC n)
  cell (i : Fin 34) : OnRow tightRow fun n =>
    (∑ p ∈ (tightRootAxis n).filter (fun p => (tightPrice tightRootCells n p).group = i),
      (tightRootTerm n p - tightIdeal n p (tightPrice tightRootCells n p).mainNum)) ≤
      tightRow.unitMass n * (tightRootFee i : ℝ)

structure TightMarkedRemaining : Prop where
  cell (i : Fin 15) : OnRow tightRow fun n =>
    (∑ p ∈ (tightMarkedAxis n).filter (fun p => (tightPrice tightMarkedCells n p).group = i),
      (tightIdeal n p (tightPrice tightMarkedCells n p).mainNum - tightMarkedTerm n p -
        tightIdeal n p (tightPrice tightMarkedCells n p).absNum)) ≤
      tightRow.unitMass n * (tightMarkedFee i : ℝ)

theorem tightRootFromRemaining (pe : LegendreInputs.PrimeEstimates) (h : TightRootRemaining) :
    RootJob tightRow tightReceipt :=
  tightRootJob ⟨h.base, tightPaidRootMain pe, h.cell⟩

theorem tightMarkedFromRemaining (pe : LegendreInputs.PrimeEstimates) (h : TightMarkedRemaining) :
    MarkedJob tightRow tightReceipt :=
  tightMarkedJob ⟨tightPaidMarkedMain pe, tightPaidMarkedAbs pe, h.cell⟩

end LegendreP2.Proofs.G27
