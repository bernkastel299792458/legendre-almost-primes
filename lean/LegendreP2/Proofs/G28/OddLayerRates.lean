import LegendreP2.Proofs.G28.OddRates
import LegendreP2.Proofs.G28.OddGamma

/-! S7 primary Rosser rates. Jointly verify the scalar arithmetic in all 28
queries, including the 64th-layer norm and the strict Euler product.
The remaining front-table hypothesis at each query is a single real number. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private def norm64 : ℚ := 12391163/10^15
private def gammaCap : ℚ := 56145948358/10^11
private def hDen (s : ℚ) := expLowerSum (max 2 s) 16
private def hFac (s : ℚ) : ℚ := if s ≤ 3 then 1 else 3/s
private def fullFactor (s L : ℚ) : ℚ := 1 +
  (L + norm64 * (hFac s / hDen s) * (99/100)/(1-(99/100)^2))

private def scalarCheck (i : ℕ) (j : BlockJob) : Bool :=
  match j.model, tightOddLayer180 i, tightOddRates i with
  | .oddTree lev cut _, some L, some (J,_) =>
    let s := lev/cut
    let x := tightRow.tau*tightRow.lo*cut
    decide (0 < cut ∧ 0 < x ∧ 0 < hDen s ∧ 0 ≤ fullFactor s L ∧
      gammaCap/cut*(1+1/(2*x^2))*fullFactor s L ≤ J)
  | .oddTree _ _ _, _, _ => false
  | _, none, none => true
  | _, _, _ => false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem scalar_checked : ∀ i : Fin tightPlan.jobs.length,
    scalarCheck i tightPlan.jobs[i] = true := by decide +kernel

private theorem hcap_sound (n1 : type_of% expLowerSum_sound) (s : ℚ) (hs : 1 ≤ s)
    (hd : 0 < hDen s) : rosserH (s:ℝ) ≤ ((hFac s / hDen s : ℚ):ℝ) := by
  have hp : 0 < (hDen s:ℝ) := by exact_mod_cast hd
  have E := n1 (max 2 s) 16 (le_max_of_le_left (by norm_num))
  change (hDen s:ℝ) ≤ _ at E
  have hd' := one_div_le_one_div_of_le hp E
  rw [one_div, ← Real.exp_neg] at hd'
  by_cases hs2 : s ≤ 2
  · have hs3 : s ≤ 3 := hs2.trans (by norm_num)
    simpa [rosserH, show (s:ℝ) ≤ 2 by exact_mod_cast hs2, hFac, hs3, max_eq_left hs2,
      one_div] using hd'
  · have hs2' : ¬ (s:ℝ) ≤ 2 := by exact_mod_cast hs2
    rw [max_eq_right (le_of_not_ge hs2)] at hd'
    by_cases hs3 : s ≤ 3
    · simpa [rosserH, hs2', show (s:ℝ) ≤ 3 by exact_mod_cast hs3, hFac, hs3, one_div] using hd'
    · have hl : 0 < (s:ℝ) := by linarith only [hs2']
      have hh := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (3:ℝ)/s)
      simp only [rosserH, ite_eq_right hs2', ite_eq_right (show ¬ (s:ℝ) ≤ 3 by exact_mod_cast hs3),
        hFac, ite_eq_right hs3, Rat.cast_div, Rat.cast_ofNat]
      convert hh using 1 <;> ring

private theorem oddEuler_double {z : ℝ} (hz : 2 < z) : oddEuler z = 2*LegendreInputs.V z := by
  have h : oddPrimes z = (LegendreInputs.primesLT z).erase 2 := by
    ext p
    simp only [oddPrimes, LegendreInputs.primesLT, Nat.primesBelow, mem_erase, mem_range,
      mem_filter]
    constructor
    · rintro ⟨hl,hp,h2⟩; exact ⟨h2.ne', hl, hp⟩
    · rintro ⟨hne, hl,hp⟩; exact ⟨hl,hp,lt_of_le_of_ne hp.two_le hne.symm⟩
  have hm : 2 ∈ LegendreInputs.primesLT z := Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hz, Nat.prime_two⟩
  have he := Finset.mul_prod_erase (LegendreInputs.primesLT z) (fun p : ℕ => (1:ℝ)-(p:ℝ)⁻¹) hm
  rw [oddEuler, h, LegendreInputs.V]
  simp only [one_div]
  rw [← he]
  norm_num <;> ring

/-- Exact local form of the G11 front-table query. All inputs are fixed
before choosing n and q. The supplied 180-bit height is in OddRateData. -/
def OddFrontSample (lev cut L : ℚ) : Prop :=
  layerSum .upper (100027/100000) ((lev/cut:ℚ):ℝ) 64 ≤ (L:ℝ)

/-- The conclusion of G11.lossLayer64_bound at the concrete mixed K. -/
def OddNorm64 : Prop :=
  ∀ u : ℝ, 2 ≤ u → lossLayer (100027/100000) 64 u ≤ (12391163/10^15) * rosserH u

theorem tightOddMain_of_frontSample (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI)
    (n1 : type_of% expLowerSum_sound) (tail64 : OddNorm64)
    (i : Fin tightPlan.jobs.length) (lev cut L J P : ℚ)
    (model : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (layer : tightOddLayer180 i = some L) (rates : tightOddRates i = some (J,P))
    (sample : OddFrontSample lev cut L) : OddMainRate tightRow lev cut J := by
  let s := lev/cut
  let x := tightRow.tau*tightRow.lo*cut
  have check := scalar_checked i
  simp only [scalarCheck, model, layer, rates, decide_eq_true_eq] at check
  obtain ⟨hcut, hx, hden, hnF, hnum⟩ := check
  have hcx : 0 < (cut:ℝ) := by exact_mod_cast hcut
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hF : 0 ≤ (fullFactor s L:ℝ) := by exact_mod_cast hnF
  intro n hn hc
  let z := tightRow.cut n cut
  let Y := tightRow.cut n lev
  let ell := (tightRow.tau:ℝ)*logX n
  have ⟨hB, hratio, hs, _⟩ := tightTreeQuery _ (List.getElem_mem i.isLt) lev cut model n hc
  have hz : 2 < z := by change (2:ℝ) < tightRow.cut n cut; linarith only [hB]
  have hlog : Real.log z = ell*cut := by
    change Real.log (Real.exp ell ^ (cut:ℝ)) = _
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_comm]
  have hτ : (0:ℝ) < tightRow.tau := by exact_mod_cast (show 0 < tightRow.tau by decide +kernel)
  have hxl : (x:ℝ) ≤ ell*cut := by
    dsimp [x, ell]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 hτ.le) hcx.le
  have hell : 0 ≤ ell := nonneg_of_mul_nonneg_left (hx'.le.trans hxl) hcx
  have hg := oddMeanDensity_tail h rosser z Y (norm64:ℝ) hB
    (by rw [hratio]; exact_mod_cast hs) (by norm_num [norm64])
    (by simpa [norm64,OddNorm64] using tail64)
  change Real.log Y / Real.log z = (s:ℝ) at hratio
  rw [hratio] at hg
  have hu := hcap_sound n1 s hs hden
  have hfac : 1+(layerSum .upper (100027/100000) (s:ℝ) 64 +
      (norm64:ℝ)*rosserH s*0.99/(1-0.99^2)) ≤ (fullFactor s L:ℝ) := by
    have hsamp : layerSum .upper (100027/100000) (s:ℝ) 64 ≤ (L:ℝ) := sample
    calc
      _ ≤ 1+((L:ℝ)+(norm64:ℝ)*((hFac s/hDen s:ℚ):ℝ)*0.99/(1-0.99^2)) := by
        have positive : 0 ≤ (norm64:ℝ) := by norm_num [norm64]
        apply add_le_add le_rfl
        exact add_le_add hsamp (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu positive) (by norm_num))
          (by norm_num))
      _ = _ := by unfold fullFactor; push_cast; ring
  have oddNonneg : 0 ≤ oddEuler z := by
    apply prod_nonneg
    intro p hp
    have pp : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.2
    exact sub_nonneg.mpr ((div_le_one₀ (by linarith : (0:ℝ)<p)).mpr (by linarith))
  have prime := h.upper z (by linarith only [hz])
  change Real.exp Real.eulerMascheroniConstant * Real.log z * LegendreInputs.V z ≤ _ at prime
  rw [hlog] at prime
  have corr : 1/(2*(ell*cut)^2) ≤ 1/(2*(x:ℝ)^2) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx'.le hxl 2) (by norm_num))
  have hmain : ell/2 * oddEuler z ≤ (gammaCap:ℝ)/cut*(1+1/(2*(x:ℝ)^2)) := by
    have hnorm : ell/2 * oddEuler z =
        Real.exp (-Real.eulerMascheroniConstant)/cut *
        (Real.exp Real.eulerMascheroniConstant * (ell*cut) * LegendreInputs.V z) := by
      rw [oddEuler_double hz, Real.exp_neg]
      field_simp [hcx.ne', (Real.exp_pos _).ne']
      <;> ring
    rw [hnorm]
    apply (mul_le_mul_of_nonneg_left (prime.trans (add_le_add le_rfl corr)) (by positivity)).trans
    have gamma : Real.exp (-Real.eulerMascheroniConstant) ≤ (gammaCap:ℝ) := by
      simpa [gammaCap] using exp_neg_gamma_odd
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right gamma hcx.le)
      (by positivity)
  change ell/2 * _ ≤ (J:ℝ)
  calc
    _ ≤ ell/2 * (oddEuler z * (fullFactor s L:ℝ)) := mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left hfac oddNonneg)) (by positivity)
    _ = ell/2 * oddEuler z * (fullFactor s L:ℝ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hmain hF).trans (by
      have h := (Rat.cast_le (K := ℝ)).mpr hnum
      push_cast only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one,
        Rat.cast_ofNat, Rat.cast_pow] at h
      simpa only [x, Rat.cast_mul] using h)

#print axioms tightOddMain_of_frontSample

end
end LegendreP2.Proofs.G28
