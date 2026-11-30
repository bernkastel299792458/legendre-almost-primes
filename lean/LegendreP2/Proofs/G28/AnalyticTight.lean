import LegendreP2.Proofs.G28.AnalyticWheel
import LegendreP2.Proofs.G28.TightData06
import LegendreP2.Interval.Tactic

/-! S7 EXTENSION_PROOF §§I, V. Full evaluation of the last registered
block of [339,340] by an elementary modulus-30 count. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

private theorem count_mod_thirty (start width : ℕ) (hw : width ≤ 20) :
    wheelCount 30 start width ≤ 6 := by
  have ht : ∀ j : Fin 30, wheelCount 30 j 20 ≤ 6 := by decide +kernel
  apply le_trans _ (ht ⟨start % 30, Nat.mod_lt _ (by decide)⟩)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hw), ?_⟩
  change (start % 30 + i).Coprime 30
  have eq (a : ℕ) : a.Coprime 30 ↔ (a%30).Coprime 30 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm a 30, Nat.gcd_rec 30 a]
  rw [eq (start%30+i), Nat.mod_add_mod]
  exact (eq _).mp hc

private abbrev lastCell : AbelStep := tightBlock174.block.steps[0]

private theorem edge_numerics :
    (9487/10000 : ℚ) ≤ lastCell.lo ∧ lastCell.hi = tightRow.U ∧
    tightRow.U ≤ 94872/100000 ∧ tightRow.U - lastCell.lo ≤ 13/1000000 ∧
    tightRow.a ≤ lastCell.lo ∧ 94/100 ≤ tightRow.U ∧ tightRow.U - tightRow.V ≤ 1 ∧
    79/100000 ≤ lastCell.height := by decide +kernel

private theorem last_price : PrimeHeightJob tightRow tightBlock174 lastCell := by
  intro n hn hc q hq hstart
  let L := logX n
  let ell := (13/25 : ℝ) * L
  let k := tightRow.kernel n
  have hL : (339 : ℝ) ≤ L := by
    have h := hc.1
    rw [show tightRow.lo = 339 by decide +kernel] at h
    exact_mod_cast h
  have hR : L ≤ (340 : ℝ) := by exact_mod_cast (hc.2 340 (by decide +kernel))
  have hE : 0 < ell := by dsimp [ell]; linarith only [hL]
  have heD : k.D = Real.exp ell := by
    change Real.exp ((tightRow.tau : ℝ) * L) = _
    rw [show tightRow.tau = 13/25 by decide +kernel]
    push_cast; rfl
  have hD : 1 < k.D := heD ▸ (Real.one_lt_exp_iff.mpr hE)
  have hDlog : Real.log k.D = ell := by rw [heD, Real.log_exp]
  obtain ⟨hl, he, hu, hd, ha, ht, hW, hfee⟩ := edge_numerics
  have hl' := Rat.cast_le (K := ℝ) |>.mpr hl
  have hu' := Rat.cast_le (K := ℝ) |>.mpr hu
  have hd' := Rat.cast_le (K := ℝ) |>.mpr hd
  have htR := Rat.cast_le (K := ℝ) |>.mpr ht
  have hWR := Rat.cast_le (K := ℝ) |>.mpr hW
  have hfee' := Rat.cast_le (K := ℝ) |>.mpr hfee
  push_cast at hl' hu' hd' htR hWR hfee'
  have ht' : (94/100 : ℝ) ≤ k.U := htR
  have hW' : k.W ≤ 1 := hWR
  have hqmem := Nat.mem_primesBelow.mp hq
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hqmem.2.pos
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstop : (q : ℝ) < tightRow.cut n lastCell.hi := Nat.lt_ceil.mp hqmem.1
  have logcut (a : ℚ) : Real.log (tightRow.cut n a) = ell * a := by
    rw [BandRow.cut, Real.log_rpow (lt_trans zero_lt_one hD), hDlog, mul_comm]
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos (lt_trans zero_lt_one hD) _) hstart
  have hhi := Real.log_lt_log hqr hstop
  change Real.log (tightRow.cut n lastCell.lo) ≤ Real.log q at hlo
  rw [logcut] at hlo
  rw [logcut, he] at hhi
  have hlogn : L = 2 * Real.log n := by simp [L, logX, Real.log_pow]
  have low_gap : 9/4 ≤ Real.log n - Real.log q := by
    have hh := hhi.trans_le (mul_le_mul_of_nonneg_left hu' hE.le)
    dsimp [ell] at hh
    linarith only [hh, hlogn, hL]
  have high_gap : Real.log n - Real.log q ≤ 57/25 := by
    have hh := (mul_le_mul_of_nonneg_left hl' hE.le).trans hlo
    dsimp [ell] at hh
    linarith only [hh, hlogn, hR]
  have hexp : Real.exp (Real.log n - Real.log q) = (n : ℝ)/q := by
    rw [Real.exp_sub, Real.exp_log hnr, Real.exp_log hqr]
  have h9 : (9 : ℝ) < Real.exp (9/4) := by interval_cert 24 8
  have h10 : Real.exp (57/25) < (10 : ℝ) := by interval_cert 24 8
  have hlow := h9.le.trans (Real.exp_le_exp.mpr low_gap)
  have hhigh := (Real.exp_le_exp.mpr high_gap).trans h10.le
  rw [hexp, le_div_iff₀ hqr] at hlow
  rw [hexp, div_le_iff₀ hqr] at hhigh
  have hnq : 2*n ≤ 20*q := by exact_mod_cast (by linarith only [hhigh] : 2*(n:ℝ) ≤ 20*q)
  have hwidth : (n^2 + 2*n)/q - n^2/q ≤ 20 := by
    have hadd := Nat.div_le_div_right (Nat.add_le_add_left hnq (n^2)) (c := q)
    rw [Nat.add_mul_div_right _ _ hqmem.2.pos] at hadd
    omega
  have hzq : k.z ≤ q := by
    apply le_trans _ hstart
    apply Real.rpow_le_rpow_of_exponent_le hD.le
    exact_mod_cast ha
  have hz : (30 : ℝ) < k.z := by
    have hzlog : Real.log k.z = ell*(7/100) := by
      change Real.log (tightRow.cut n tightRow.a) = _
      rw [logcut, show tightRow.a = 7/100 by decide +kernel]
      push_cast; rfl
    have h30 : (30 : ℝ) < Real.exp 4 := by interval_cert 24 8
    have hh : (4 : ℝ) < ell*(7/100) := by dsimp [ell]; linarith only [hL]
    have hh' := h30.trans (Real.exp_lt_exp.mpr hh)
    have hzpos : 0 < k.z := Real.rpow_pos_of_pos (lt_trans zero_lt_one hD) _
    rwa [← hzlog, Real.exp_log hzpos] at hh'
  have hM (p : ℕ) (_ : p.Prime) (hp : p ∣ 30) : (p : ℝ) < k.z :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (by decide : 0 < 30) hp)).trans_lt hz
  have hcount := outerCharge_le_wheelCount tightRow n q 30 hD (by decide +kernel)
    hqmem.2.pos hzq hM
  have h6 := count_mod_thirty (n^2/q+1) _ hwidth
  have hC : 0 ≤ k.W - k.w q := sub_nonneg.mpr (min_le_left _ _)
  let t := Real.log q / ell
  have hleft : (lastCell.lo : ℝ) ≤ t := (le_div_iff₀ hE).mpr (by simpa [mul_comm] using hlo)
  have h94 : (94/100 : ℝ) ≤ t := by linarith only [hl', hleft]
  have hcurve : (1 : ℝ) ≤ 9*(k.U-1/3)*t^2 := by
    calc
      _ ≤ 9*((94:ℝ)/100-1/3)*(94/100)^2 := by norm_num
      _ ≤ _ := by gcongr; linarith only [ht']
  have hdiff : k.U - t ≤ 13/1000000 := by
    change (tightRow.U : ℝ) - t ≤ _
    linarith only [hd', hleft]
  have hCsmall : k.W - k.w q ≤ 13/1000000 := by
    apply sub_le_comm.mp
    change k.W - 13/1000000 ≤ min k.W
      (min (Real.log q / Real.log k.D - k.V) (k.curve*9*(k.U-1/3)*(Real.log q / Real.log k.D)^2))
    have hcurve1 : k.curve = 1 := by
      change (tightRow.curve : ℝ) = 1
      rw [show tightRow.curve = 1 by decide +kernel, Rat.cast_one]
    rw [hDlog, hcurve1, one_mul]
    change k.W - 13/1000000 ≤ min k.W (min (t-k.V) (9*(k.U-1/3)*t^2))
    refine le_min (by linarith) (le_min ?_ (by linarith only [hW', hcurve]))
    dsimp only [Skeleton.Greaves.W]
    linarith only [hdiff]
  have hpaid : (6 : ℝ)*(13/1000000)*ell ≤ 18*lastCell.height := by
    dsimp [ell]; linarith only [hR, hfee']
  change outerCharge tightRow n q ≤ tightRow.unitMass n * lastCell.height / q + 0
  rw [add_zero]
  have hunit : tightRow.unitMass n = (2*n)/ell := by
    unfold BandRow.unitMass
    rw [show tightRow.delta = 0 by decide +kernel, show tightRow.tau = 13/25 by decide +kernel]
    push_cast; simp [ell, L]
  rw [hunit, le_div_iff₀ hqr]
  have hcost : outerCharge tightRow n q ≤ 6*(13/1000000) :=
    hcount.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h6) hC).trans
      (by linarith only [hCsmall]))
  calc
    _ ≤ (6 : ℝ)*(13/1000000)*q := mul_le_mul_of_nonneg_right hcost hqr.le
    _ ≤ (2 * n)/ell * lastCell.height := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hE]
      have hqpaid := mul_le_mul_of_nonneg_right hpaid hqr.le
      have hnpaid := mul_le_mul_of_nonneg_right hlow (by linarith only [hfee'] : 0 ≤ (lastCell.height : ℝ))
      linarith only [hqpaid, hnpaid]

/-- Every fine step of the original final block, with its frozen height. -/
theorem tightBlock174_prices : ∀ s ∈ tightBlock174.block.steps,
    PrimeHeightJob tightRow tightBlock174 s := by
  intro s hs
  change s ∈ [lastCell] at hs
  simpa only [List.mem_singleton.mp hs] using last_price

/-- The chosen wheel plan charges its full debit in the height. -/
theorem tightBlock174_osc : OscillationJob tightRow tightBlock174 := by
  intro n _ _
  change OuterKernel.pointwise.paysOscillation tightRow n tightBlock174.block
  simp only [OuterKernel.paysOscillation, OuterKernel.remainderAt, Finset.sum_const_zero]
  rw [show tightBlock174.block.oscillation = 0 by decide +kernel, Rat.cast_zero, mul_zero]

#print axioms tightBlock174_prices
#print axioms tightBlock174_osc

end LegendreP2.Proofs.G28
