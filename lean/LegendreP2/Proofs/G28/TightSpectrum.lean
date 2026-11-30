import LegendreP2.Proofs.G28.SpectrumData
import LegendreP2.Proofs.G28.TightData
import LegendreP2.Proofs.G28.Rows

/-! U2t-S7-00. Each square uses its original V6 layout, integer cutoff
and separate grants for the absolute mass and the nonzero frequencies. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def tightSplit (i : ℕ) : Option SpectralSplit := (tightSpectra[i]?).join

private def splitOK (j : BlockJob) (v : Option SpectralSplit) : Bool :=
  match j.model, v with
  | .square .., some cost => cost.check j.block
  | .square .., none => false
  | _, none => true
  | _, some _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ i : Fin tightPlan.jobs.length, splitOK tightPlan.jobs[i] (tightSplit i) = true := by
  decide +kernel

def TightSpectralFees (constant : Bool) : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (v : SpectralSplit), tightSplit i = some v →
    ∀ (rad cut share : ℚ), tightPlan.jobs[i].model = .square rad cut share →
      v.Paid tightRow tightPlan.jobs[i].block rad cut share constant

theorem tightSquareOsc_of_fees (f : FourierAPI) (sq : SelbergAPI)
    (dc : TightSpectralFees true) (ac : TightSpectralFees false) :
    SquareOscillations tightRow tightPlan := by
  intro i rad cut share model
  have ok := checked i
  change splitOK tightPlan.jobs[i] (tightSplit i.val) = true at ok
  have reduce (j : BlockJob) (v : Option SpectralSplit) (hj : j.model = .square rad cut share) :
      splitOK j v = v.elim false (fun s => s.check j.block) := by
    cases v <;> simp [splitOK, hj]
  rw [reduce _ _ model] at ok
  cases hv : tightSplit i with
  | none => simp [hv] at ok
  | some v =>
    rw [hv] at ok
    apply squareOsc_of_split f sq _ _ _ _ _ model (by decide +kernel) _ v ok
      (dc i v hv _ _ _ model) (ac i v hv _ _ _ model)
    intro n hn hc
    have hL : 0 ≤ logX n := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hn))
    unfold BandRow.unitMass
    rw [show tightRow.delta = 0 by decide +kernel, show tightRow.tau = 13/25 by decide +kernel]
    push_cast
    positivity

end LegendreP2.Proofs.G28
