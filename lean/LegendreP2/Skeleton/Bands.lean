import LegendreP2.Skeleton.BandsData
import LegendreP2.Skeleton.BandsTasks
import LegendreP2.Skeleton.Wheel

/-! S8 [130,339], S7 [339,468], S5 [468,∞). The receipts quantify over a
single choice of bounds for the whole real row, including the terminal ray.
Each mathematical replay obligation has an independent one-sided conclusion. -/
namespace LegendreP2.Skeleton

inductive UpperStage | s8 | s7 | s5
  deriving DecidableEq

def UpperStage.rows : UpperStage → List BandRow
  | .s8 => s8Rows | .s7 => s7Rows | .s5 => s5Rows

def UpperStage.start : UpperStage → ℚ
  | .s8 => 130 | .s7 => 339 | .s5 => 468

def UpperStage.stop : UpperStage → Option ℚ
  | .s8 => some 339 | .s7 => some 468 | .s5 => none

set_option maxRecDepth 20000 in
theorem upperCoverage (stage : UpperStage) : chainCheck stage.rows stage.start stage.stop = true := by
  cases stage <;> decide

def upperRowOK (r : BandRow) : Bool := decide (r.Admissible ∧ 130 ≤ r.lo ∧ 1/10^24 = r.eps)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem upperRowsChecked (stage : UpperStage) : stage.rows.all upperRowOK = true := by
  cases stage <;> decide +kernel

private def slackBase : BandRow := ⟨130, none, 0, 0, 0, 0, 1/10^24, 0, 0, 0⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem upperSlack : slackBase.DegreeOK := by
  exact degreeOK_of_test slackBase 48 (by decide +kernel)

theorem upperGeometry (stage : UpperStage) (r : BandRow) (hr : r ∈ stage.rows) :
    r.Admissible ∧ r.DegreeOK := by
  have ht := List.all_eq_true.mp (upperRowsChecked stage) r hr
  obtain ⟨ha, h130, he⟩ := (of_decide_eq_true ht : r.Admissible ∧ 130 ≤ r.lo ∧ 1/10^24 = r.eps)
  refine ⟨ha, ?_⟩
  have hl : (130 : ℝ) ≤ r.lo := by exact_mod_cast h130
  have hε : (1/10^24 : ℝ) = r.eps := by rw [← he]; norm_num
  change 2 * Real.exp (-(r.lo : ℝ)/2) < (r.eps : ℝ) * r.lo
  have hbase : 2 * Real.exp (-(130 : ℝ)/2) < (1/10^24 : ℝ)*130 := by
    simpa [BandRow.DegreeOK, slackBase] using upperSlack
  calc
    _ ≤ 2 * Real.exp (-(130 : ℝ)/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ < _ := hbase.trans_le (by rw [← hε]; exact mul_le_mul_of_nonneg_left hl (by positivity))

/-- T2c · S5 ASSEMBLY §§3–4 and V5 CERTIFICATE_AUDIT, half-line discussion.
Dependencies: derivative of t^k exp(-d t); 90–200 lines, medium.
Inverse logarithms at zero gap are separate decreasing factors. -/
theorem tail_power (C d L₀ L : ℝ) (k : ℕ) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hL : 0 < L₀) (ht : L₀ ≤ L) (hgap : (k : ℝ) ≤ d * L₀) :
    C * L^k * Real.exp (-d*L) ≤ C * L₀^k * Real.exp (-d*L₀) := by sorry

def TailControl : Prop := ∀ (C d L₀ L : ℝ) (k : ℕ), 0 ≤ C → 0 ≤ d →
  0 < L₀ → L₀ ≤ L → (k : ℝ) ≤ d * L₀ →
  C * L^k * Real.exp (-d*L) ≤ C * L₀^k * Real.exp (-d*L₀)

/-- Net root, marked and bad-square budgets from the three disjoint groups
of columns in the S5 log. A missing key produces zero; the finite check
would then fail on these strictly positive grant rows. -/
def s5Positive (r : BandRow) : PositiveReceipt :=
  ((s5PositiveTable.lookup r.lo).getD ⟨0,0,0⟩)

set_option maxRecDepth 20000 in
theorem s5PositiveChecks : s5Rows.all (fun r => (s5Positive r).check r) = true := by decide +kernel

/-- U1a · S5 MAIN_S5, ASSEMBLY §2 root and Buchstab deduct-back. Depends on
RosserAPI, FourierAPI and tail_power. 900–1900 lines, high. -/
theorem s5RootPrices (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : RootJob r (s5Positive r) := by sorry

/-- U1b · S5 MAIN_S5, ASSEMBLY §2 marked p-axis. Depends on RosserAPI,
FourierAPI, strict H endpoints and tail_power. 1000–2400 lines, high. -/
theorem s5MarkedPrices (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : MarkedJob r (s5Positive r) := by sorry

/-- U1c · S5 ASSEMBLY §§1,4 and S1 WEIGHTS §4. Depends on the fixed
bad-square budget and SelbergAPI.bad (hard window). 300–750 lines, medium. -/
theorem s5BadPrices (sq : SelbergAPI) (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) :
    BadSquareJob r (s5Positive r) := by sorry

/-- U1d · S7 EXTENSION_PROOF §4; S8 CERT_S8 §3.
Dependencies: mixed Rosser envelope, effective prime estimates, square costs,
signed positive-axis errors and Numeric checks. For each
input row reconstruct root, marked, bad rational enclosures before the
positive receipt check. 1600–3700 lines plus data, very high. -/
theorem middlePositiveTable (stage : UpperStage) (hstage : stage ≠ .s5)
    (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI) (sq : SelbergAPI) (fourier : FourierAPI)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : PositiveReceipt, PositiveRegistration r p := by sorry

theorem upperPositiveTable (stage : UpperStage) (h : LegendreInputs.PrimeEstimates)
    (r : BandRow) (hr : r ∈ stage.rows) : ∃ p : PositiveReceipt, PositiveRegistration r p := by
  by_cases hs : stage = .s5
  · subst stage
    exact ⟨s5Positive r, List.all_eq_true.mp s5PositiveChecks r hr,
      s5RootPrices h rosserAPI fourierAPI tail_power r hr,
      s5MarkedPrices h rosserAPI fourierAPI tail_power r hr,
      s5BadPrices selbergAPI tail_power r hr⟩
  · exact middlePositiveTable stage hs h rosserAPI selbergAPI fourierAPI r hr

/-- U2 · S5 LEDGER_S5/PAIR_S5 and ASSEMBLY §4; S7 JOINT_PROOF/FOURIER_PROOF
and EXTENSION_PROOF §§1–4; S8 FINITE8/PHASE8/CERT_S8 §§1–3. Dependencies:
RosserAPI, SelbergAPI, FourierAPI, prime estimates including Hleft at both
endpoints, tail_power, wheel mask and moment tables. Build one rational grid,
upper-bound each full selected block, supply the individual endpoint errors
and certify their *global* jump budget. 4500–11000 lines plus data, very high. -/
theorem registerOuterPlan (stage : UpperStage) (h : LegendreInputs.PrimeEstimates)
    (rosser : RosserAPI) (sq : SelbergAPI) (wheel : WheelAPI) (fourier : FourierAPI) (tail : TailControl)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : OuterPlan, NegativeRegistration r p := by sorry

theorem upperBand (stage : UpperStage) (h : LegendreInputs.PrimeEstimates) (r : BandRow)
    (hr : r ∈ stage.rows) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) : Good n := by
  obtain ⟨ha, hd⟩ := upperGeometry stage r hr
  obtain ⟨hk, _, hm⟩ := band_geometry r n hn hc ha hd
  obtain ⟨pos, cp⟩ := upperPositiveTable stage h r hr
  obtain ⟨pc, hp⟩ := upperPositiveReceipts r pos cp
  obtain ⟨neg, cn⟩ := registerOuterPlan stage h rosserAPI selbergAPI wheelAPI fourierAPI tail_power r hr
  exact bandWitness r n hn hc ha hd ⟨pos.bound r n pc (hp n hn hc) hm.le,
    upperNegativeReceipts h r ha neg cn n hn hc hk.base hm.le⟩

theorem stageWitness (stage : UpperStage) (h : LegendreInputs.PrimeEstimates)
    (n : ℕ) (hn : 1 ≤ n) (hl : (stage.start : ℝ) ≤ logX n)
    (hu : ∀ t ∈ stage.stop, logX n ≤ (t : ℝ)) : Good n := by
  obtain ⟨r, hr, hc⟩ := chainCovers (upperCoverage stage) _ hl hu
  exact upperBand stage h r hr n hn hc

theorem upperRay (h : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n)
    (hl : 130 ≤ logX n) : Good n := by
  by_cases h339 : logX n ≤ 339
  · apply stageWitness .s8 h n hn
    · simpa [UpperStage.start] using hl
    · simpa [UpperStage.stop] using h339
  by_cases h468 : logX n ≤ 468
  · apply stageWitness .s7 h n hn
    · simpa [UpperStage.start] using (le_of_not_ge h339)
    · simpa [UpperStage.stop] using h468
  · apply stageWitness .s5 h n hn
    · simpa [UpperStage.start] using (le_of_not_ge h468)
    · simp [UpperStage.stop]

end LegendreP2.Skeleton
