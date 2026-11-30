import LegendreP2.Proofs.G27.TightBaseFromLayers
import LegendreP2.Proofs.G27.TightRootBlock

/-! S7 EXTENSION_PROOF §4. The common upper tree in each of the 34
Buchstab debits needs one numerical layer query at its exact fixed ratio. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

def rootLayerRatio (i : Fin 34) : ℚ :=
  (rootBlockTotal i - (13/25)*rootBlockHi i) / ((13/25)*rootBlockLo i)

def rootLayerAllowance (i : Fin 34) : ℚ :=
  2*rootBlockLo i*tightMoney (rootBlockHeight i) /
    ((tightRow.U-tightRow.V)*(11230/10000))-1

def TightUpperLayerPrice (i : Fin 34) : Prop :=
  ∀ j : ℕ, layerSum .upper (100027/100000) (rootLayerRatio i : ℝ) j ≤
    (rootLayerAllowance i : ℝ)

private theorem rootCutChecks (i : Fin 34) :
    (28:ℚ) ≤ (13/25)*rootBlockLo i*339 ∧ 0 < (13/25)*rootBlockLo i ∧
    100 ≤ (rootBlockTotal i-(13/25)*rootBlockHi i)*339 ∧ 1 ≤ rootLayerRatio i ∧
    0 ≤ 1+rootLayerAllowance i := by
  exact (of_decide_eq_true (by decide +kernel : decide (∀ k : Fin 34,
    (28:ℚ) ≤ (13/25)*rootBlockLo k*339 ∧ 0 < (13/25)*rootBlockLo k ∧
    100 ≤ (rootBlockTotal k-(13/25)*rootBlockHi k)*339 ∧ 1 ≤ rootLayerRatio k ∧
    0 ≤ 1+rootLayerAllowance k) = true)) i

theorem tightRootBlock_of_layers (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (i : Fin 34) (layers : TightUpperLayerPrice i) : TightRootBlockDensity i := by
  intro n hn hc
  let z := rootBlockCut i n
  let Y := rootBlockLevel i n
  let a : ℚ := (13/25)*rootBlockLo i
  let d : ℚ := rootBlockTotal i - (13/25)*rootBlockHi i
  let w : ℚ := tightRow.U-tightRow.V
  have hL : 339 ≤ logX n := by
    simpa only [show tightRow.lo=339 by rfl, Rat.cast_ofNat] using hc.1
  have Lpos : 0 < logX n := by linarith
  have ze : z = Real.exp ((a:ℝ)*logX n) := by
    simpa [z,a,rootBlockCut] using tight_cut_at n (rootBlockLo i)
  have Ye : Y = Real.exp ((d:ℝ)*logX n) := by
    simp only [Y, d, rootBlockLevel, show tightRow.tau=13/25 by rfl]
  have zlog : Real.log z = (a:ℝ)*logX n := by rw [ze,Real.log_exp]
  have Ylog : Real.log Y = (d:ℝ)*logX n := by rw [Ye,Real.log_exp]
  obtain ⟨h28,ha,h100,hrat,hlen⟩ := rootCutChecks i
  change 28 ≤ a*339 at h28
  change 0 < a at ha
  change 100 ≤ d*339 at h100
  have ha' : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have hd' : 0 ≤ (d:ℝ) := Rat.cast_nonneg.mpr (by linarith only [h100])
  have log28 : 28 ≤ Real.log z := by
    rw [zlog]
    exact (show (28:ℝ) ≤ (a:ℝ)*339 by exact_mod_cast h28).trans
      (mul_le_mul_of_nonneg_left hL ha'.le)
  have zpos : 0 < z := ze ▸ Real.exp_pos _
  have zz := hybridThreshold.trans_le ((Real.exp_le_exp.mpr log28).trans_eq (Real.exp_log zpos))
  have Y100 : 100 ≤ Y := by
    rw [Ye]
    apply le_trans _ (Real.add_one_le_exp _)
    have h1 := mul_le_mul_of_nonneg_left hL hd'
    have h2 : (100:ℝ) ≤ (d:ℝ)*339 := by exact_mod_cast h100
    linarith
  have ratio : Real.log Y/Real.log z = (rootLayerRatio i:ℝ) := by
    rw [Ylog,zlog]
    change (d:ℝ)*logX n/((a:ℝ)*logX n) = ((d/a:ℚ):ℝ)
    push_cast
    field_simp [ne_of_gt Lpos, ne_of_gt ha']
  obtain ⟨t,hcap, hb⟩ := hybridLossWitness pe rs .upper z Y zz Y100 (by simp)
    (by rw [ratio]; exact_mod_cast hrat)
  refine ⟨t,hcap,?_⟩
  have hEU := tightEulerBounds pe log28 zpos
  have hzE : 0 ≤ oddEuler z := by
    apply nonneg_of_mul_nonneg_right (show 0 ≤ Real.log z * oddEuler z by linarith only [hEU.1])
    linarith only [log28]
  rw [ratio] at hb
  have loss := hb.trans (mul_le_mul_of_nonneg_left (layers _) hzE)
  have hf := rs.failure .upper (oddPrimes z) t Y (fun p hp => (Finset.mem_filter.mp hp).2.1)
  change densityMain .upper (oddPrimes z) t Y = oddEuler z + 1 * _ at hf
  have hd : densityMain .upper (oddPrimes z) t Y ≤ oddEuler z * (1+(rootLayerAllowance i:ℝ)) := by
    linarith only [loss,hf]
  have hlog : 0 < Real.log z := by linarith only [log28]
  have hu : oddEuler z ≤ 1.1230/Real.log z := (le_div_iff₀ hlog).mpr (by linarith only [hEU.2])
  have H := hd.trans (mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+(rootLayerAllowance i:ℝ) by
    exact_mod_cast hlen))
  have hw : (tightRow.kernel n).W = (w:ℝ) := by simp [w,BandRow.kernel,Greaves.W]
  have hw0 : 0 < (w:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have mass : tightRow.unitMass n = 2*n/((13/25)*logX n) := by
    simp [BandRow.unitMass, show tightRow.delta=0 by rfl, show tightRow.tau=13/25 by rfl]
  rw [hw,mass]
  apply (mul_le_mul_of_nonneg_left H (mul_nonneg hw0.le (Nat.cast_nonneg n))).trans
  rw [zlog]
  apply le_of_eq
  change (w:ℝ)*n*(1.1230/((a:ℝ)*logX n) *
    (1+((2*rootBlockLo i*tightMoney (rootBlockHeight i)/(w*(11230/10000))-1:ℚ):ℝ))) = _
  push_cast
  have A : (a:ℝ) = (13/25)*(rootBlockLo i:ℝ) := by simp [a]
  field_simp [ne_of_gt ha', ne_of_gt Lpos, ne_of_gt hw0]
  rw [A]
  ring

end LegendreP2.Proofs.G27
