import LegendreP2.Proofs.G28.PrimeBlockCount
import LegendreP2.Proofs.G28.OddRates
import LegendreP2.Proofs.G28.OddBlock
import LegendreP2.Proofs.G28.OddSpectrumData
import LegendreP2.Proofs.G28.FullGramSlab

/-! S7-00. Discharge the small d contribution to each of the 28 odd-tree
oscillations, for every n in the row. Each comparison uses the original
prime block, its own Greaves amplitude, and its own outward-rounded fee. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private def recipGrant (a b : ℚ) : ℚ := b/a - 1 + (42/100)/(339*(13/25)*a)^3
private def shortOK (j : BlockJob) (v : OddSpectrum) : Prop :=
  let a := j.block.lo
  let b := j.block.hi
  let gap := 1/2 - (13/25)*b
  0 < a ∧ a ≤ b ∧ 23 ≤ 339*(13/25)*a ∧ 0 ≤ gap ∧ 0 ≤ oddAmplitude tightRow a ∧
    0 ≤ recipGrant a b ∧ 0 ≤ v.small ∧
    recipGrant a b * oddAmplitude tightRow a * 64 * (340*(13/25)) ≤
      2*v.small*gramExpLower (gap*339) ∧
    1 ≤ v.order ∧ 0 ≤ v.dc ∧ 0 ≤ v.ac ∧ v.small + v.dc + v.ac = j.block.oscillation

private instance (j : BlockJob) (v : OddSpectrum) : Decidable (shortOK j v) := by
  unfold shortOK; infer_instance

private def matchJob (j : BlockJob) (v : Option OddSpectrum) : Bool :=
  match j.model, v with
  | .oddTree .., some spec => decide (shortOK j spec)
  | .oddTree .., none => false
  | _, some _ => false
  | _, none => true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem data_checked : ∀ i : Fin tightPlan.jobs.length,
    matchJob tightPlan.jobs[i] (oddSpectrum i.val) = true := by decide +kernel

theorem oddSpectrum_exists (i : Fin tightPlan.jobs.length) (lev cut : ℚ) (B : ℕ)
    (m : tightPlan.jobs[i].model = .oddTree lev cut B) :
    ∃ v, oddSpectrum i.val = some v ∧ 1 ≤ v.order ∧ 0 ≤ v.dc ∧ 0 ≤ v.ac ∧
      v.small + v.dc + v.ac = tightPlan.jobs[i].block.oscillation := by
  have h := data_checked i
  cases eq : oddSpectrum i.val with
  | none => simp only [matchJob, m, eq, Bool.false_eq_true] at h
  | some v =>
    have ok : shortOK tightPlan.jobs[i] v := by simpa only [matchJob, m, eq, decide_eq_true_eq] using h
    exact ⟨v, rfl, ok.2.2.2.2.2.2.2.2⟩

theorem blockWeight_cap (r : BandRow) (n : ℕ) (j : OuterBlock)
    (ha : 0 ≤ j.lo) (hk : (r.kernel n).Valid) :
    (∑ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q|) ≤
      ((blockPrimes r n j).card:ℝ) * oddAmplitude r j.lo := by
  calc
    _ ≤ ∑ _q ∈ blockPrimes r n j, (oddAmplitude r j.lo:ℝ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨prime, lo⟩ := mem_filter.mp hq
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      exact amplitude_le r n q ⟨j.lo,j.hi,0,0,0⟩ hk (Nat.mem_primesBelow.mp prime).2.pos ha lo
    _ = _ := by simp

theorem tightOddSmallFee (h : LegendreInputs.PrimeEstimates) (i : Fin tightPlan.jobs.length)
    (lev cut : ℚ) (B : ℕ) (m : tightPlan.jobs[i].model = .oddTree lev cut B)
    (v : OddSpectrum) (spec : oddSpectrum i.val = some v) (n : ℕ)
    (hn : 1 ≤ n) (hc : tightRow.Contains (logX n)) (hk : (tightRow.kernel n).Valid) :
    let b := tightPlan.jobs[i].block
    let Q := blockPrimes tightRow n b
    (∑ q ∈ Q, |(tightRow.kernel n).W-(tightRow.kernel n).w q|)*64 ≤ tightRow.unitMass n*v.small := by
  let j := tightPlan.jobs[i]
  let a := j.block.lo
  let b := j.block.hi
  let A := oddAmplitude tightRow a
  let R := recipGrant a b
  let g : ℚ := 1/2-(13/25)*b
  let E := gramExpLower (g*339)
  let ell := (13/25:ℝ)*logX n
  let X := Real.exp (ell*b)
  let Q := blockPrimes tightRow n j.block
  have ok : shortOK j v := by simpa only [matchJob, m, spec, decide_eq_true_eq, j] using data_checked i
  obtain ⟨ha, hab, tier, hg, hA, hR, hS, cert, _⟩ := ok
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have ab : (a:ℝ) ≤ b := by exact_mod_cast hab
  have Apos : (0:ℝ) ≤ A := by exact_mod_cast hA
  have Rp : (0:ℝ) ≤ R := by exact_mod_cast hR
  have sp : (0:ℝ) ≤ v.small := by exact_mod_cast hS
  have Llo : (339:ℝ) ≤ logX n := by exact_mod_cast hc.1
  have Lhi : logX n ≤ (340:ℝ) := by exact_mod_cast hc.2 340 (by decide +kernel)
  have ellpos : 0 < ell := by dsimp [ell]; linarith
  have elllo : 339*(13/25:ℝ) ≤ ell := by dsimp [ell]; linarith
  have ellhi : ell ≤ 340*(13/25:ℝ) := by dsimp [ell]; linarith
  have cutEq (u : ℚ) : tightRow.cut n u = Real.exp (ell*u) := by
    change Real.exp ((tightRow.tau:ℝ)*logX n) ^ (u:ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, show tightRow.tau = 13/25 by decide +kernel]
    push_cast; ring
  have card : (Q.card:ℝ) ≤ X*R := by
    have num := (Rat.cast_le (K := ℝ)).mpr tier
    push_cast at num
    have count := expBlock_count h (339*(13/25)) ell a b (by norm_num) elllo ap ab num
    simpa only [Q, blockPrimes, cutEq, X, R, recipGrant, a, b, Rat.cast_div, Rat.cast_sub,
      Rat.cast_add, Rat.cast_pow, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat] using count
  have sumw : (∑ q ∈ Q, |(tightRow.kernel n).W-(tightRow.kernel n).w q|) ≤ X*R*A := by
    exact (blockWeight_cap _ _ _ ha.le hk).trans (mul_le_mul_of_nonneg_right card Apos)
  have gx : 0 ≤ (g:ℝ) := by exact_mod_cast hg
  have power : X * E ≤ n := by
    have expE := gramExpLower_le (x := g*339) (mul_nonneg hg (by norm_num))
    have logn : logX n = 2*Real.log n := by simp [logX, Real.log_pow]
    have gg := mul_le_mul_of_nonneg_left Llo gx
    have phase : ell*(b:ℝ)+(g*339 : ℚ) ≤ Real.log n := by
      dsimp [ell, g] at *
      push_cast at *
      nlinarith only [gg, logn]
    calc
      _ ≤ X*Real.exp ((g*339:ℚ):ℝ) := mul_le_mul_of_nonneg_left expE (Real.exp_pos _).le
      _ = Real.exp (ell*b+(g*339:ℚ)) := (Real.exp_add ..).symm
      _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr phase
      _ = n := Real.exp_log (Nat.cast_pos.mpr hn)
  have fee : (R:ℝ)*A*64*(340*(13/25)) ≤ 2*(v.small:ℝ)*E := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr cert
    push_cast only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div] at hc'
    exact hc'
  have unit : tightRow.unitMass n = 2*n/ell := by
    unfold BandRow.unitMass
    rw [show tightRow.delta = 0 by decide +kernel, show tightRow.tau = 13/25 by decide +kernel]
    push_cast
    simp [ell]
  dsimp only
  rw [unit]
  apply (mul_le_mul_of_nonneg_right sumw (by norm_num : (0:ℝ) ≤ 64)).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ ellpos]
  calc
    _ = X*((R:ℝ)*A*64*ell) := by ring
    _ ≤ X*((R:ℝ)*A*64*(340*(13/25))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ellhi (by positivity)) (Real.exp_pos _).le
    _ ≤ X*(2*(v.small:ℝ)*E) := mul_le_mul_of_nonneg_left fee (Real.exp_pos _).le
    _ = (X*E)*(2*(v.small:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right power (by positivity : 0 ≤ 2*(v.small:ℝ))).trans_eq (by ring)
end
end LegendreP2.Proofs.G28
