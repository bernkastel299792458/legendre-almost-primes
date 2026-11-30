import LegendreP2.Proofs.G27.MarkedSupport

/-! S7 [339,340], first three marked coarse cells. Discharge their true
odd-lattice errors by the 22050 period. Only lower-tree densities at their
actual marked endpoints remain. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

/-- Cap the usable amplitude by the absolute allowance frozen for this
fine cell, retaining the actual weight as an upper limit. -/
def tightAbsAmp (n p : ℕ) : ℝ :=
  min ((tightRow.kernel n).w p)
    ((tightMoney (tightPrice tightMarkedCells n p).absNum : ℝ) / (tightAbsoluteRate : ℝ))

private def fineWeight (u : ℚ) :=
  min (tightRow.U-tightRow.V) (min (u-tightRow.V) (9*(tightRow.U-1/3)*u^2))

private def ampFits : ℚ → List (TightCell 15) → Bool
  | _, [] => true
  | u, s :: rest =>
    decide (s.group.val < 3 → 0 ≤ fineWeight u ∧
      fineWeight u * tightAbsoluteRate ≤ tightMoney s.absNum) && ampFits s.hi rest

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem tightAbsoluteAmplitudes : ampFits (7/100) tightMarkedCells = true := by decide +kernel

def TightAbsDensity (i : Fin 15) : Prop := OnRow tightRow fun n =>
  ∀ p ∈ tightMarkedAxis n, (tightPrice tightMarkedCells n p).group = i →
    ∃ (Y : ℝ) (tags : ℕ → ℝ), 0 ≤ Y ∧ (p:ℝ)*Y ≤ tightRootLevel n ∧
      ModulusCap .lower tags (tightRow.kernel n).Z Y (0.10331*Y) ∧
      tightIdeal n p (tightPrice tightMarkedCells n p).mainNum ≤
        tightAbsAmp n p * ((n/p : ℝ) * densityMain .lower (oddPrimes (tightRow.kernel n).Z) tags Y)

private theorem weight_nonneg_on_axis (n p : ℕ) (hc : tightRow.Contains (logX n))
    (hp : p ∈ tightMarkedAxis n) : 0 ≤ (tightRow.kernel n).w p := by
  have hlo : tightRow.lo = 339 := rfl
  have hτ : tightRow.tau = 13/25 := rfl
  have hL : 339 ≤ logX n := by simpa only [hlo, Rat.cast_ofNat] using hc.1
  let k := tightRow.kernel n
  have hb : 1 < k.D := by
    change 1 < Real.exp ((tightRow.tau:ℝ) * logX n)
    rw [Real.one_lt_exp_iff, hτ]
    push_cast
    linarith
  have hkz : k.D ^ (tightRow.a:ℝ) ≤ p := (mem_filter.mp hp).2
  have ha : k.V ≤ (tightRow.a:ℝ) := Rat.cast_le.mpr (by decide +kernel)
  have hV : 0 ≤ k.W := sub_nonneg.mpr (Rat.cast_le.mpr (by decide +kernel))
  have hU : 0 ≤ k.U - 1/3 := by
    have h : (1/3 : ℚ) ≤ tightRow.U := by decide +kernel
    change 0 ≤ (tightRow.U:ℝ) - 1/3
    exact sub_nonneg.mpr (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr h)
  have ht : k.V ≤ Real.log p / Real.log k.D := by
    apply ha.trans
    apply (le_div_iff₀ (Real.log_pos hb)).mpr
    simpa only [Real.log_rpow (lt_trans zero_lt_one hb)] using
      Real.log_le_log (Real.rpow_pos_of_pos (lt_trans zero_lt_one hb) _) hkz
  change 0 ≤ min k.W (min (_ - k.V) (k.curve * 9 * (k.U - 1/3) * _^2))
  have hcurve : 0 ≤ k.curve := by change 0 ≤ ((1:ℚ):ℝ); norm_num
  exact le_min hV (le_min (sub_nonneg.mpr ht) (by positivity))

theorem tightAbsoluteCell (rs : RosserAPI) (residue : type_of% residue_mass)
    (i : Fin 15) (hi : i.val < 3) (density : TightAbsDensity i) :
    OnRow tightRow fun n =>
    (∑ p ∈ (tightMarkedAxis n).filter (fun p => (tightPrice tightMarkedCells n p).group = i),
      (tightIdeal n p (tightPrice tightMarkedCells n p).mainNum - tightMarkedTerm n p -
        tightIdeal n p (tightPrice tightMarkedCells n p).absNum)) ≤
      tightRow.unitMass n * (tightMarkedFee i : ℝ) := by
  intro n hn hc
  have hzero := (show ∀ j : Fin 15, j.val < 3 → tightMarkedFee j = 0 by decide +kernel) i hi
  rw [hzero, Rat.cast_zero, mul_zero]
  apply Finset.sum_nonpos
  intro p hp
  obtain ⟨hp, hi'⟩ := Finset.mem_filter.mp hp
  obtain ⟨Y,tags,hY,hpY,hcap,hmain⟩ := density n hn hc p hp hi'
  have hpP := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  have hpl : 0 < (p:ℝ) := Nat.cast_pos.mpr hpP.pos
  have hrate : 0 < (tightAbsoluteRate : ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have hA : 0 ≤ tightAbsAmp n p := le_min (weight_nonneg_on_axis n p hc hp)
    (div_nonneg (by unfold tightMoney; positivity) hrate.le)
  have hδ : tightRow.delta = 0 := rfl
  have hb : tightRow.b = 37/200 := rfl
  have hτ : tightRow.tau = 13/25 := rfl
  have hZ : 2 < (tightRow.kernel n).Z := by
    have hL := hc.1
    rw [show tightRow.lo = 339 from rfl, Rat.cast_ofNat] at hL
    change 2 < Real.exp ((tightRow.tau:ℝ)*logX n) ^ (tightRow.b:ℝ)
    rw [← Real.exp_mul, hτ,hb]
    push_cast
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith
  have hS := (quotientTree_bounds rs n 0 p (tightRow.kernel n).Z tags Y hZ).1
  rw [quotientTree_expansion residue .lower _ _ _ _ _ _ hn hpP.pos (by norm_num)] at hS
  norm_num only [sub_zero, one_mul] at hS
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hS
  have he := treeLatticeError_hard .lower n p (tightRow.kernel n).Z tags Y
    (0.10331*Y) hn hpP.pos (by positivity) hcap
  have hrough := tightMarkedSupportFee n p hn hc hp Y hY hpY
  have hM : 0 ≤ tightRow.unitMass n := by
    have hL := hc.1
    rw [show tightRow.lo = 339 from rfl, Rat.cast_ofNat] at hL
    unfold BandRow.unitMass
    rw [hδ, hτ]
    push_cast
    positivity
  let count := roughModuliCount (tightRow.kernel n).Z (0.10331 * Y)
  have hAprice : tightAbsAmp n p * (tightAbsoluteRate : ℝ) ≤
      (tightMoney (tightPrice tightMarkedCells n p).absNum : ℝ) :=
    (le_div_iff₀ hrate).mp (min_le_right ..)
  have hfee : tightAbsAmp n p * count ≤ tightIdeal n p (tightPrice tightMarkedCells n p).absNum := by
    apply (le_div_iff₀ hpl).mpr
    change (tightAbsAmp n p)*count*(p:ℝ) ≤ _
    calc
      _ = tightAbsAmp n p * ((p:ℝ)*count) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrough hA
      _ = tightRow.unitMass n * (tightAbsAmp n p * (tightAbsoluteRate:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAprice hM
  have hQ : 0 ≤ quotientSift n 0 p (tightRow.kernel n).Z := by
    unfold quotientSift weightedTotal
    apply Finset.sum_nonneg
    intro m _
    simp only [windowWeight, ite_true]
    unfold siftIndicator
    split_ifs <;> norm_num
  unfold tightMarkedTerm
  rw [hδ, Rat.cast_zero]
  have hQ' := mul_le_mul_of_nonneg_right
    (show tightAbsAmp n p ≤ (tightRow.kernel n).w p from min_le_left ..) hQ
  have hE := (neg_abs_le (treeLatticeError .lower n 0 p (tightRow.kernel n).Z tags Y))
  change |treeLatticeError .lower n 0 p (tightRow.kernel n).Z tags Y| ≤ count at he
  linarith only [hmain, mul_le_mul_of_nonneg_left hS hA, hQ', hfee,
    mul_le_mul_of_nonneg_left (le_trans (neg_le_neg he) hE) hA]

end LegendreP2.Proofs.G27
