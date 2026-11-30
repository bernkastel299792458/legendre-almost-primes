import LegendreP2.Proofs.G28.TightFullSquares
import LegendreP2.Proofs.G28.RestrictedFees
import LegendreP2.Proofs.G28.TightSpectrum
import LegendreP2.Proofs.G28.OddBlocks
import LegendreP2.Proofs.G28.TightSquare54
import LegendreP2.Proofs.G28.TightSquare53
import LegendreP2.Proofs.G28.TightRow
import LegendreP2.Proofs.G28.TightWheelVerified

/-! U2t-S7-00. Only unclosed cell tariffs and block-frequency estimates
are passed to the row owner. All closed cells retain their frozen heights. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton LegendreInputs

def EarlySquareFees : Prop :=
  ∀ (i : Fin tightPlan.jobs.length), i.val < 54 → ∀ rad cut : ℚ,
    tightPlan.jobs[i].model = .square rad cut 1 →
      ∀ s ∈ tightPlan.jobs[i].block.steps, SquareTariff tightRow s rad cut

/-- The 116 heights on lcm-out blocks 16 to 42. -/
def EarlyLcmFees : Prop :=
  ∀ (i : Fin tightPlan.jobs.length), i.val < 43 → ∀ rad cut : ℚ,
    tightPlan.jobs[i].model = .square rad cut 1 →
      ∀ s ∈ tightPlan.jobs[i].block.steps, SquareTariff tightRow s rad cut

set_option maxRecDepth 20000 in
private theorem absolute_models : ∀ i : Fin tightPlan.jobs.length,
    43 ≤ i.val → i.val < 53 → tightPlan.jobs[i].model = .pointwise := by decide +kernel

theorem earlySquareFees_of_lcm (h : PrimeEstimates) (sq : SelbergAPI)
    (geometry : type_of% band_geometry) (fees : EarlyLcmFees) : EarlySquareFees := by
  intro i bound rad cut model s hs
  by_cases early : i.val < 43
  · exact fees i early _ _ model _ hs
  by_cases next : i.val=53
  · exact tightSquare53_index h sq (fun n hn hc =>
      (geometry _ n hn hc (by decide +kernel) tightDegree).1) i next _ _ model _ hs
  · rw [absolute_models i (by omega) (by omega)] at model
    cases model

def OddFees : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (lev cut : ℚ),
    tightPlan.jobs[i].model = .oddTree lev cut 463181 →
      ∀ s ∈ tightPlan.jobs[i].block.steps, OddTariff tightRow s lev cut

def PointFees : Prop :=
  ∀ (i : Fin tightPlan.jobs.length), i.val < 163 →
    tightPlan.jobs[i].block.method ≠ .fourierRosser →
    tightPlan.jobs[i].block.method ≠ .fourierSquare →
    ∀ s ∈ tightPlan.jobs[i].block.steps, PrimeHeightJob tightRow tightPlan.jobs[i] s

private def squareCovered (i : ℕ) (j : BlockJob) : Bool :=
  match j.model with
  | .square .. => decide (i < 55 ∨ TightFullIndex i) || (restrictedWitness i).isSome
  | _ => true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem coverage : ∀ i : Fin tightPlan.jobs.length, squareCovered i.val tightPlan.jobs[i] = true := by
  decide +kernel

theorem tightSquareFees_of_early (h : PrimeEstimates) (sq : SelbergAPI) (fees : EarlySquareFees) :
    TightSquareFees := by
  intro i rad cut model s hs
  have pass := coverage i
  unfold squareCovered at pass
  rw [model] at pass
  simp only [Bool.or_eq_true] at pass
  obtain early | known := pass
  · obtain early | full := of_decide_eq_true early
    · by_cases solved : i.val = 54
      · exact tightSquare54_index h sq i solved _ _ model _ hs
      · exact fees i (by omega) _ _ model _ hs
    · exact tightFullSquareFees sq.full i full _ _ model _ hs
  · cases hv : restrictedWitness i.val with
    | none => simp [hv] at known
    | some v => exact tightRestrictedFees h sq i v hv _ _ model _ hs

theorem tightOther_of_tariffs (rs : RosserAPI) (sq : SelbergAPI) (geometry : type_of% band_geometry)
    (odd : OddFees) (point : PointFees) : TightOtherPrices := by
  intro i _ nonsquare s hs
  by_cases late : 163 ≤ i.val
  · exact tightVerifiedWheel_prices i late s hs
  by_cases tree : tightPlan.jobs[i].block.method = .fourierRosser
  · obtain ⟨lev, cut, model, ok⟩ := tightTreeDomain _ (List.getElem_mem i.isLt) tree
    apply oddCell_price rs sq _ _ _ _ _ model (ok _ hs) _ _ (odd i _ _ model _ hs)
    · exact fun n hn hc => (geometry _ n hn hc (by decide +kernel) tightDegree).1
    · rw [show tightRow.delta = 0 by decide]; norm_num
  · exact point i (Nat.lt_of_not_ge late) tree nonsquare s hs

theorem tightOddFees_of_samples (h : PrimeEstimates) (rs : RosserAPI)
    (geometry : type_of% band_geometry) (n1 : type_of% expLowerSum_sound)
    (norm : OddNorm64) (long : TightOddLongSamples) (three : OddFrontSample 3 1 tightOddLayerThree)
    (pairs : TightOddPositivePairs) : OddFees :=
  tightOddTariffs h rs n1 norm (fun n hn hc =>
    (geometry _ n hn hc (by decide +kernel) tightDegree).1) long three pairs

theorem tightRegistration_of_tariffs (h : PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    (f : FourierAPI) (geometry : type_of% band_geometry)
    (early : EarlySquareFees) (odd : OddFees) (point : PointFees)
    (dc : TightSpectralFees true) (ac : TightSpectralFees false)
    (trees : TreeOscillations tightRow tightPlan) : NegativeRegistration tightRow tightPlan :=
  tightRegistration sq geometry (tightSquareFees_of_early h sq early)
    (tightOther_of_tariffs rs sq geometry odd point) (tightSquareOsc_of_fees f sq dc ac) trees

theorem tightDebit_of_tariffs (h : PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    (f : FourierAPI) (geometry : type_of% band_geometry) (knots : type_of% highKnotSound)
    (block : type_of% block_of_signed) (combine : type_of% combineOuter) (abel : type_of% freezeAbel)
    (early : EarlySquareFees) (odd : OddFees) (point : PointFees)
    (dc : TightSpectralFees true) (ac : TightSpectralFees false)
    (trees : TreeOscillations tightRow tightPlan)
    (n : ℕ) (hn : 1 ≤ n) (hc : tightRow.Contains (logX n)) :
    negativeTotal n tightRow.delta (tightRow.kernel n) ≤ tightRow.unitMass n *
      ((75736586368503372859638375629 / 25000000000000000000000000000 : ℚ) : ℝ) :=
  tightDebit h sq geometry knots block combine abel (tightSquareFees_of_early h sq early)
    (tightOther_of_tariffs rs sq geometry odd point) (tightSquareOsc_of_fees f sq dc ac) trees n hn hc

theorem tightRegistration_of_samples (h : PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    (f : FourierAPI) (geometry : type_of% band_geometry)
    (n1 : type_of% expLowerSum_sound) (early : EarlyLcmFees)
    (norm : OddNorm64) (long : TightOddLongSamples) (three : OddFrontSample 3 1 tightOddLayerThree)
    (pairs : TightOddPositivePairs) (point : PointFees)
    (dc : TightSpectralFees true) (ac : TightSpectralFees false)
    (trees : TreeOscillations tightRow tightPlan) : NegativeRegistration tightRow tightPlan :=
  tightRegistration_of_tariffs h rs sq f geometry (earlySquareFees_of_lcm h sq geometry early)
    (tightOddFees_of_samples h rs geometry n1 norm long three pairs) point dc ac trees

theorem tightDebit_of_samples (h : PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    (f : FourierAPI) (geometry : type_of% band_geometry) (knots : type_of% highKnotSound)
    (block : type_of% block_of_signed) (combine : type_of% combineOuter) (abel : type_of% freezeAbel)
    (n1 : type_of% expLowerSum_sound) (early : EarlyLcmFees)
    (norm : OddNorm64) (long : TightOddLongSamples) (three : OddFrontSample 3 1 tightOddLayerThree)
    (pairs : TightOddPositivePairs) (point : PointFees)
    (dc : TightSpectralFees true) (ac : TightSpectralFees false)
    (trees : TreeOscillations tightRow tightPlan)
    (n : ℕ) (hn : 1 ≤ n) (hc : tightRow.Contains (logX n)) :
    negativeTotal n tightRow.delta (tightRow.kernel n) ≤ tightRow.unitMass n *
      ((75736586368503372859638375629 / 25000000000000000000000000000 : ℚ) : ℝ) :=
  tightDebit_of_tariffs h rs sq f geometry knots block combine abel (earlySquareFees_of_lcm h sq geometry early)
    (tightOddFees_of_samples h rs geometry n1 norm long three pairs) point dc ac trees n hn hc

end LegendreP2.Proofs.G28
