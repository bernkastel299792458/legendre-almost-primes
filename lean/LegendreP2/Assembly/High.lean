import LegendreP2.Assembly.Analytic
import LegendreP2.Assembly.HighRemaining
import LegendreP2.Proofs.G01.N2
import LegendreP2.Proofs.G11.Layer64
import LegendreP2.Proofs.G26.TailPower
import LegendreP2.Proofs.G27.BadRows

/-! S8/S7/S5. The closed rows above 130 use G27's positive registrations
and G28's negative registrations for the same row and the same window. -/
namespace LegendreP2.Assembly

open Skeleton

private def slackBase : BandRow := ⟨130, none, 0, 0, 0, 0, 1/10^24, 0, 0, 0⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem upperSlack : slackBase.DegreeOK :=
  Assembly.degreeOK_of_test slackBase 48 (by decide +kernel)

theorem upperGeometry (stage : UpperStage) (r : BandRow) (hr : r ∈ stage.rows) :
    r.Admissible ∧ r.DegreeOK := by
  have ht := List.all_eq_true.mp (upperRowsChecked stage) r hr
  obtain ⟨ha, h130, he⟩ :=
    (of_decide_eq_true ht : r.Admissible ∧ 130 ≤ r.lo ∧ 1/10^24 = r.eps)
  refine ⟨ha, ?_⟩
  have hl : (130 : ℝ) ≤ r.lo := by exact_mod_cast h130
  have hε : (1/10^24 : ℝ) = r.eps := by rw [← he]; norm_num
  change 2 * Real.exp (-(r.lo : ℝ)/2) < (r.eps : ℝ) * r.lo
  have hbase : 2 * Real.exp (-(130 : ℝ)/2) < (1/10^24 : ℝ)*130 := by
    simpa [BandRow.DegreeOK, slackBase] using Assembly.upperSlack
  calc
    _ ≤ 2 * Real.exp (-(130 : ℝ)/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ < _ := hbase.trans_le (by rw [← hε]; exact mul_le_mul_of_nonneg_left hl (by positivity))

theorem upperPositiveTable (rest : HighPositiveRemaining) (stage : UpperStage)
    (h : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : PositiveReceipt, PositiveRegistration r p := by
  by_cases hs : stage = .s5
  · subst stage
    exact ⟨s5Positive r, List.all_eq_true.mp s5PositiveChecks r hr,
      Proofs.G27.s5RootPrices rest.s5Roots h Assembly.rosserAPI Assembly.fourierAPI
        Proofs.G26.tail_power r hr,
      Proofs.G27.s5MarkedPrices rest.s5Marks h Assembly.rosserAPI Assembly.fourierAPI
        Proofs.G26.tail_power r hr,
      Proofs.G27.s5BadPrices Assembly.selbergAPI Proofs.G26.tail_power r hr⟩
  · exact Proofs.G27.middlePositiveTable rest.roots rest.marks rest.bads stage hs h
      Assembly.rosserAPI Assembly.selbergAPI Assembly.fourierAPI r hr

theorem registerOuterPlan (rest : HighNegativeRemaining) (stage : UpperStage)
    (h : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : OuterPlan, NegativeRegistration r p :=
  Proofs.G28.registerFromTariffs Proofs.G21.band_geometry Proofs.G01.expLowerSum_sound
    Proofs.G01.expBox_sound rest.early (Proofs.G11.lossLayer64_bound _ (by norm_num))
    rest.long rest.three rest.pairs
    rest.point rest.dc rest.ac rest.oddAC rest.plans rest.checked rest.prices rest.square
    rest.tree stage h Assembly.rosserAPI Assembly.selbergAPI Assembly.wheelAPI
    Assembly.fourierAPI Proofs.G26.tail_power r hr

theorem upperBand (stage : UpperStage) (h : LegendreInputs.PrimeEstimates)
    (r : BandRow) (hr : r ∈ stage.rows)
    (positive : ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : ∃ p : OuterPlan, NegativeRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) : Good n := by
  obtain ⟨ha, hd⟩ := Assembly.upperGeometry stage r hr
  obtain ⟨hk, _, hm⟩ := Proofs.G21.band_geometry r n hn hc ha hd
  obtain ⟨pos, cp⟩ := positive
  obtain ⟨pc, hp⟩ := upperPositiveReceipts r pos cp
  obtain ⟨neg, cn⟩ := negative
  exact Assembly.bandWitness r n hn hc ha hd ⟨pos.bound r n pc (hp n hn hc) hm.le,
    Assembly.upperNegativeReceipts h r ha neg cn n hn hc hk.base hm.le⟩

theorem stageWitness (stage : UpperStage) (h : LegendreInputs.PrimeEstimates)
    (positive : ∀ r ∈ stage.rows, ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : ∀ r ∈ stage.rows, ∃ p : OuterPlan, NegativeRegistration r p)
    (n : ℕ) (hn : 1 ≤ n)
    (hl : (stage.start : ℝ) ≤ logX n) (hu : ∀ t ∈ stage.stop, logX n ≤ (t : ℝ)) :
    Good n := by
  obtain ⟨r, hr, hc⟩ := chainCovers (upperCoverage stage) _ hl hu
  exact Assembly.upperBand stage h r hr (positive r hr) (negative r hr) n hn hc

/-- Direct entry point for row owners who deliver complete registrations. -/
theorem upperRay_of_registrations (h : LegendreInputs.PrimeEstimates)
    (positive : ∀ (stage : UpperStage) (r : BandRow), r ∈ stage.rows →
      ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : ∀ (stage : UpperStage) (r : BandRow), r ∈ stage.rows →
      ∃ p : OuterPlan, NegativeRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hl : 130 ≤ logX n) : Good n := by
  by_cases h339 : logX n ≤ 339
  · apply Assembly.stageWitness .s8 h (positive .s8) (negative .s8) n hn
    · simpa [UpperStage.start] using hl
    · simpa [UpperStage.stop] using h339
  by_cases h468 : logX n ≤ 468
  · apply Assembly.stageWitness .s7 h (positive .s7) (negative .s7) n hn
    · simpa [UpperStage.start] using (le_of_not_ge h339)
    · simpa [UpperStage.stop] using h468
  · apply Assembly.stageWitness .s5 h (positive .s5) (negative .s5) n hn
    · simpa [UpperStage.start] using (le_of_not_ge h468)
    · simp [UpperStage.stop]

theorem upperRay (rest : HighRemaining) (h : LegendreInputs.PrimeEstimates)
    (n : ℕ) (hn : 1 ≤ n) (hl : 130 ≤ logX n) : Good n :=
  upperRay_of_registrations h
    (fun stage => Assembly.upperPositiveTable rest.toHighPositiveRemaining stage h)
    (fun stage => Assembly.registerOuterPlan rest.toHighNegativeRemaining stage h) n hn hl

end LegendreP2.Assembly
