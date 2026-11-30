import LegendreP2.Proofs.G27.TightBaseFromLayers
import LegendreP2.Proofs.G27.MarkedGrid

/-! S7 EXTENSION_PROOF §4, positive marked lower trees. Freeze the
per-entry one-sided loss allowance and use one tag witness for all
heights sharing a lower-tree level. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

def markedExponent (e : MarkedInterval) : ℚ :=
  markedBlockTotal e.2.group - (13/25)*
    (if e.2.group.val < 3 then e.2.hi else markedBlockHi e.2.group)

def markedLayerRatio (e : MarkedInterval) : ℚ := markedExponent e / ((13/25)*(37/200))
def markedLayerAllowance (e : MarkedInterval) : ℚ :=
  1 - (2*(37/200)*tightMoney e.2.mainNum)/(markedWeight e.1*(11228/10000))

def TightMarkedLayerPrice (e : MarkedInterval) : Prop :=
  ∀ j : ℕ, layerSum .lower (100027/100000) (markedLayerRatio e:ℝ) j ≤
    (markedLayerAllowance e:ℝ)

private def good (e : MarkedInterval) : Bool :=
  decide (2 ≤ markedLayerRatio e ∧ 100 ≤ markedExponent e * 339 ∧
    0 < markedWeight e.1 ∧ 0 ≤ 1-markedLayerAllowance e)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem all_good : markedEntries.all good = true := by decide +kernel

private theorem good_of_mem {e : MarkedInterval} (he : e ∈ markedEntries) :
    2 ≤ markedLayerRatio e ∧ 100 ≤ markedExponent e * 339 ∧
    0 < markedWeight e.1 ∧ 0 ≤ 1-markedLayerAllowance e :=
  of_decide_eq_true (List.all_eq_true.mp all_good e he)

/-- One choice of tags for every entry with a common total level. The
loss may subsequently be compared with a different allowance for each
entry, without choosing new tags for neighboring primes. -/
theorem markedWitnessAt (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (n : ℕ) (hc : tightRow.Contains (logX n)) (d : ℚ)
    (hrat : 2 ≤ d / ((13/25)*(37/200))) (hheight : 100 ≤ d*339) :
    let z := (tightRow.kernel n).Z
    let Y := Real.exp ((d:ℝ)*logX n)
    ∃ t : ℕ → ℝ, ModulusCap .lower t z Y (0.10331*Y) ∧
      ∀ e ∈ markedEntries, markedExponent e = d → TightMarkedLayerPrice e →
        tightRow.unitMass n * (tightMoney e.2.mainNum:ℝ) ≤
          (markedWeight e.1:ℝ) * ((n:ℝ) * densityMain .lower (oddPrimes z) t Y) := by
  dsimp only
  let z := (tightRow.kernel n).Z
  let Y := Real.exp ((d:ℝ)*logX n)
  have hL : 339 ≤ logX n := by
    simpa only [show tightRow.lo=339 by rfl, Rat.cast_ofNat] using hc.1
  have Lpos : 0 < logX n := by linarith
  have ze : z = Real.exp ((13/25)*(37/200)*logX n) := by
    have h : z = tightRow.cut n (37/200) := rfl
    rw [h, tight_cut_at]
    norm_num
  have zlog : Real.log z = (13/25)*(37/200)*logX n := by rw [ze,Real.log_exp]
  have Ylog : Real.log Y = (d:ℝ)*logX n := Real.log_exp _
  have log28 : 28 ≤ Real.log z := by rw [zlog]; linarith only [hL]
  have zpos : 0 < z := ze ▸ Real.exp_pos _
  have zz := hybridThreshold.trans_le ((Real.exp_le_exp.mpr log28).trans_eq (Real.exp_log zpos))
  have hd : 0 ≤ (d:ℝ) := Rat.cast_nonneg.mpr (by linarith only [hheight])
  have Y100 : 100 ≤ Y := by
    have h1 : (100:ℝ) ≤ (d:ℝ)*339 := by exact_mod_cast hheight
    have h2 := mul_le_mul_of_nonneg_left hL hd
    exact (show 100 ≤ (d:ℝ)*logX n+1 by linarith).trans (Real.add_one_le_exp _)
  have d2 : 2*((13/25)*(37/200):ℝ) ≤ (d:ℝ) := by
    have h := (le_div_iff₀ (by norm_num : (0:ℚ) < (13/25)*(37/200))).mp hrat
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr h
  have ratio : Real.log Y / Real.log z = ((d / ((13/25)*(37/200)):ℚ):ℝ) := by
    rw [Ylog,zlog]
    push_cast
    field_simp [ne_of_gt Lpos]
    <;> ring
  have hroot : z ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [ze, sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right d2 Lpos.le]
  obtain ⟨t, hcap, hbound⟩ := hybridLossWitness pe rs .lower z Y zz Y100 (fun _ => hroot)
    (by rw [ratio]; exact_mod_cast hrat)
  refine ⟨t,hcap,?_⟩
  change ∀ e ∈ markedEntries, markedExponent e = d → TightMarkedLayerPrice e →
    tightRow.unitMass n * (tightMoney e.2.mainNum:ℝ) ≤
      (markedWeight e.1:ℝ) * ((n:ℝ) * densityMain .lower (oddPrimes z) t Y)
  intro e he hde hprice
  have rEq : (markedLayerRatio e:ℝ) = Real.log Y/Real.log z := by
    rw [ratio,markedLayerRatio,hde]
  have hpr := hprice (oddPrimes z).card
  rw [rEq] at hpr
  let w := markedWeight e.1
  obtain ⟨_, _, hW, hA⟩ := good_of_mem he
  have hw : 0 < (w:ℝ) := Rat.cast_pos.mpr hW
  have hnon : (0:ℝ) ≤ 1-(markedLayerAllowance e:ℝ) := by exact_mod_cast hA
  have hE := (tightEulerBounds pe log28 zpos).1
  have hlog : 0 < Real.log z := by linarith only [log28]
  have hE0 : 0 ≤ oddEuler z := nonneg_of_mul_nonneg_right
    (by linarith only [hE] : 0 ≤ Real.log z * oddEuler z) hlog
  have hfee := hbound.trans (mul_le_mul_of_nonneg_left hpr hE0)
  have hf := rs.failure .lower (oddPrimes z) t Y (fun p hp => (Finset.mem_filter.mp hp).2.1)
  change densityMain .lower (oddPrimes z) t Y = oddEuler z + (-1) * _ at hf
  have hdens : (1.1228/Real.log z) * (1-(markedLayerAllowance e:ℝ)) ≤
      densityMain .lower (oddPrimes z) t Y := by
    apply (mul_le_mul_of_nonneg_right
      (show (1.1228/Real.log z) ≤ oddEuler z from (div_le_iff₀ hlog).mpr
        (by linarith only [hE])) hnon).trans
    linarith only [hfee,hf]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdens (Nat.cast_nonneg n)) hw.le)
  rw [zlog]
  have mass : tightRow.unitMass n = 2*n/((13/25)*logX n) := by
    simp [BandRow.unitMass, show tightRow.delta=0 by rfl, show tightRow.tau=13/25 by rfl]
  rw [mass]
  apply le_of_eq
  change _ = (w:ℝ)*(n*(1.1228/((13/25)*(37/200)*logX n)*
    (1-((1-(2*(37/200)*tightMoney e.2.mainNum)/(w*(11228/10000)):ℚ):ℝ))))
  push_cast
  field_simp [ne_of_gt hw,ne_of_gt Lpos]
  <;> ring

theorem markedWitnessEntry (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (n : ℕ) (hc : tightRow.Contains (logX n)) (e : MarkedInterval) (he : e ∈ markedEntries) :
    let z := (tightRow.kernel n).Z
    let Y := Real.exp ((markedExponent e:ℝ)*logX n)
    ∃ t : ℕ → ℝ, ModulusCap .lower t z Y (0.10331*Y) ∧
      ∀ u ∈ markedEntries, markedExponent u = markedExponent e → TightMarkedLayerPrice u →
        tightRow.unitMass n * (tightMoney u.2.mainNum:ℝ) ≤
          (markedWeight u.1:ℝ) * ((n:ℝ) * densityMain .lower (oddPrimes z) t Y) :=
  markedWitnessAt pe rs n hc _ (good_of_mem he).1 (good_of_mem he).2.1

end LegendreP2.Proofs.G27
