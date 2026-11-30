import LegendreP2.Proofs.G25.BadBudget
import LegendreP2.Proofs.G25.PositiveDomain

/-! S9 §6. The [105,108] hybrid bad-square column via the alternative
30-wheel split, with one fixed cutoff for the entire closed interval. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton LegendreP2.Interval
noncomputable section

private abbrev row := (hybridRow 0).band
private abbrev T : ℕ := 10^15

private theorem row_values :
    row.lo = 105 ∧ row.hi = some 108 ∧ row.tau = 103/200 ∧ row.a = 87/1000 ∧
    row.delta = 23/100 ∧ 0 ≤ row.V ∧ row.U-row.V ≤ 1 ∧
    646/100000 ≤ (hybridPrices 0).bad := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 700000 in
private theorem exp_bounds :
    (10^22:ℝ) ≤ Real.exp (105/2) ∧ Real.exp 54 ≤ (10^24:ℝ) ∧
    (110:ℝ) < Real.exp (103/200 * 105 * (87/1000)) ∧
    1000 ≤ Real.exp 7 ∧ 20000 ≤ Real.exp 10 := by
  have lower (s t : ℚ) (h : s ≤ (expPoint 20 t).lo) : (s:ℝ) ≤ Real.exp (t:ℝ) :=
    (Rat.cast_le.mpr h).trans (expPoint_sound 20 t).1
  have upper (s t : ℚ) (h : (expPoint 20 t).hi ≤ s) : Real.exp (t:ℝ) ≤ (s:ℝ) :=
    (expPoint_sound 20 t).2.trans (Rat.cast_le.mpr h)
  have h₁ := lower (10^22) (105/2) (by decide +kernel)
  have h₂ := upper (10^24) 54 (by decide +kernel)
  have h₃ := lower (11001/100) (103/200 * 105 * (87/1000)) (by decide +kernel)
  have h₄ := lower 1000 7 (by decide +kernel)
  have h₅ := lower 20000 10 (by decide +kernel)
  push_cast at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,(by norm_num : (110:ℝ) < 11001/100).trans_le h₃,h₄,h₅⟩

/-- All analytic and rational comparisons in this row's bad column are
discharged here. L4, L3 and the two geometry lemmas retain their skeleton types. -/
theorem hybridBad105 (table : type_of% lowTableChecks)
    (split : type_of% squareSplit_sound) (wheel : type_of% wheelCap_sound)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test) : HybridBadJob 0 := by
  intro n hn hc
  obtain ⟨hlo,hhi,ht,ha,hd,hv,hW,hbad⟩ := row_values
  have hL := hc.1
  change (row.lo:ℝ) ≤ logX n at hL
  rw [hlo] at hL
  have hH := hc.2 108 (by change _ ∈ row.hi; simp [hhi])
  push_cast at hL hH
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := exp_bounds
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from hn)
  have hnexp : Real.exp (logX n/2) = n := by
    rw [logX, Real.log_pow]
    push_cast
    rw [show 2*Real.log n/2 = Real.log n by ring, Real.exp_log hnpos]
  have nlo : (10^22:ℝ) ≤ n := h₁.trans
    ((Real.exp_le_exp.mpr (by linarith only [hL])).trans_eq hnexp)
  have nhi : (n:ℝ) ≤ 10^24 := hnexp.symm.trans_le
    ((Real.exp_le_exp.mpr (by linarith only [hH])).trans h₂)
  let k := row.kernel n
  have hz : 110 < k.z := by
    change 110 < (Real.exp ((row.tau:ℝ)*logX n)) ^ (row.a:ℝ)
    rw [← Real.exp_mul,ht,ha]
    push_cast
    exact h₃.trans_le (Real.exp_le_exp.mpr (by linarith only [hL]))
  have ell : 54 ≤ Real.log k.D := by
    change 54 ≤ Real.log (Real.exp ((row.tau:ℝ)*logX n))
    rw [Real.log_exp,ht]; push_cast
    linarith only [hL]
  have hV : 0 ≤ k.V := Rat.cast_nonneg.mpr hv
  have hW' : k.W ≤ 1 := by
    change (row.U:ℝ)-row.V ≤ 1
    exact_mod_cast hW
  have hP (p : ℕ) (M : ℝ) (hM : 0 ≤ M) (hp : (p:ℝ) ≤ Real.exp M) :
      badPriceAt k p ≤ M/54 := by
    have hlog : Real.log p ≤ M := by
      by_cases hp0 : p=0
      · simpa only [hp0,Nat.cast_zero,Real.log_zero] using hM
      · exact (Real.log_le_iff_le_exp (by positivity)).mpr hp
    apply max_le (by positivity)
    apply (min_le_right ..).trans
    apply (sub_le_self _ hV).trans
    apply (div_le_iff₀ (by linarith only [ell])).mpr
    exact hlog.trans (by nlinarith only [mul_le_mul_of_nonneg_left ell hM])
  have bound := squareSplit_thirty n T k hz
    (fun p hp => hP p 7 (by norm_num) ((by exact_mod_cast hp : (p:ℝ) ≤ 1000).trans h₄))
    (fun p hp => hP p 10 (by norm_num) ((by exact_mod_cast hp : (p:ℝ) ≤ 20000).trans h₅))
    (fun _ => max_le zero_le_one ((min_le_left ..).trans hW'))
  have chk := table (hybridRow 0) (List.getElem_mem ..)
  obtain ⟨hk,_,hmass⟩ := geom row n hn hc chk.1 (degree _ _ chk.2.1)
  have hcut : ∀ p : ℕ, p ∈ (30:ℕ).primeFactors → (p:ℝ) < k.z := by
    intro p hp
    have h := Nat.le_of_dvd (by decide : 0 < 30) (Nat.dvd_of_mem_primeFactors hp)
    exact (by exact_mod_cast h : (p:ℝ) ≤ 30).trans_lt ((by norm_num : (30:ℝ)<110).trans hz)
  have hp := split wheel n 30 T hn (by decide) k hk hcut row.delta
    (by rw [hd]; norm_num)
  apply hp.trans (bound.trans _)
  have divn := Nat.div_mul_le_self (n^2+2*n) ((T+1)^2)
  have hdiv : (((n^2+2*n)/(T+1)^2:ℕ):ℝ) * ((T:ℝ)+1)^2 ≤ (n:ℝ)^2+2*n := by
    exact_mod_cast divn
  have hm : (n:ℝ)/40 ≤ row.unitMass n := by
    unfold BandRow.unitMass
    rw [ht,hd]
    push_cast
    apply (le_div_iff₀ (by linarith only [hL])).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hH hnpos.le,hnpos]
  have hfee : (646/100000:ℝ) ≤ (hybridPrices 0).bad := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hbad
  apply le_trans _ (mul_le_mul hm hfee (by norm_num) hmass.le)
  push_cast
  norm_num [T] at hdiv ⊢
  nlinarith only [nlo,hdiv,mul_le_mul_of_nonneg_left nhi hnpos.le,hnpos]

end
end LegendreP2.Proofs.G25
