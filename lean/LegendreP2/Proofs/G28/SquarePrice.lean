import LegendreP2.Proofs.G28.SquareCells
import LegendreP2.Proofs.G28.AnalyticWheel
import LegendreP2.Proofs.G28.TightCommon
import LegendreP2.Interval.Tactic

/-! S7 singleton discount and Gram price on [339,340].
Strip the prime from each squarefree multiple in the Selberg numerator.
The smaller full Gram sum bounds its coefficient at the actual marked
prime. The rational row checks below use the resulting pointwise discount. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private theorem full_mem {d : ℕ} {R : ℝ} :
    d ∈ gramSupport R R ↔ (d : ℝ) < R ∧ 0 < d ∧ Squarefree d := by
  simp only [gramSupport, mem_filter, mem_range, Nat.lt_ceil]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
    fun ⟨hl, hd, hs⟩ => ⟨hl, hd, hs, fun _ hp =>
      lt_of_le_of_lt (by exact_mod_cast Nat.le_of_mem_primeFactors hp) hl⟩⟩

private theorem support_sub_full (R C : ℝ) : gramSupport R C ⊆ gramSupport R R := by
  intro d hd
  obtain ⟨hr, hp, hs, _⟩ := mem_filter.mp hd
  exact full_mem.mpr ⟨Nat.lt_ceil.mp (mem_range.mp hr), hp, hs⟩

/-- Stripping a marked prime pays its totient exactly and shrinks the
radius to R/p. The bound is valid even at integer values of R/p. -/
theorem primeCoeff_gram (R C : ℝ) (p : ℕ) (hp : p.Prime) (hR : 1 < R) :
    |selbergCoeff (gramSupport R C) p| * gram (gramSupport R C) ≤
      (p : ℝ)/((p : ℝ)-1) * gram (gramSupport (R/p) (R/p)) := by
  classical
  let S := gramSupport R C
  let T := S.filter (p ∣ ·)
  let small := gramSupport (R/p) (R/p)
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hG : 0 < gram S := by
    apply sum_pos' (fun _ _ => by positivity)
    refine ⟨1, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (by simpa using hR)),
      by decide, squarefree_one, ?_⟩, by simp⟩
    intro u hu
    rw [Nat.primeFactors_one] at hu
    exact (notMem_empty u hu).elim
  have prop {d : ℕ} (hd : d ∈ T) : d / p ∈ small ∧
      ((d.totient : ℝ) : ℝ) = ((p : ℝ)-1) * (d / p).totient := by
    obtain ⟨hm, hpd⟩ := mem_filter.mp hd
    obtain ⟨hlt, hpos, hsf⟩ := full_mem.mp (support_sub_full R C hm)
    have he := Nat.mul_div_cancel' hpd
    have hcop := Nat.coprime_of_squarefree_mul (he.symm ▸ hsf)
    have hc : (p : ℝ) * (d/p : ℕ) = d := by exact_mod_cast he
    refine ⟨full_mem.mpr ⟨(lt_div_iff₀ hpp).mpr (by rwa [mul_comm, hc]),
      Nat.div_pos (Nat.le_of_dvd hpos hpd) hp.pos,
      hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)⟩, ?_⟩
    conv_lhs => rw [← he, Nat.totient_mul hcop, Nat.totient_prime hp]
    push_cast [Nat.cast_sub hp.one_le]
    rfl
  have hsum : (∑ d ∈ T, (d.totient : ℝ)⁻¹) ≤
      (∑ k ∈ small, (k.totient : ℝ)⁻¹) / ((p : ℝ)-1) := by
    calc
      _ = (∑ d ∈ T, ((d/p).totient : ℝ)⁻¹) / ((p : ℝ)-1) := by
        rw [sum_div]; apply sum_congr rfl; intro d hd
        rw [(prop hd).2, mul_inv_rev, div_eq_mul_inv]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        apply sum_le_sum_of_injOn (fun d => d/p)
        · intro i hi j hj heq
          exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
            ((congrArg (p*·) heq).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
        · exact image_subset_iff.mpr fun _ hd => (prop hd).1
        · intro _ _; exact le_rfl
        · intros; positivity
  have hμ {d : ℕ} (hs : Squarefree d) : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs, Int.cast_one]
  change |selbergCoeff S p| * gram S ≤ _
  rw [selbergCoeff, abs_mul, abs_of_pos hpp, mul_assoc]
  calc
    _ ≤ (p : ℝ) * ((∑ d ∈ T, |(ArithmeticFunction.moebius (d/p) : ℝ) *
        ArithmeticFunction.moebius d / (gram S * d.totient)|) * gram S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hG.le) hpp.le
    _ = (p : ℝ) * ∑ d ∈ T, (d.totient : ℝ)⁻¹ := by
      rw [sum_mul]; congr 1; apply sum_congr rfl; intro d hd
      obtain ⟨hm, hpd⟩ := mem_filter.mp hd
      obtain ⟨_, hdpos, hs⟩ := full_mem.mp (support_sub_full R C hm)
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
      rw [abs_div, abs_mul, hμ hs, hμ (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)),
        abs_of_pos (mul_pos hG hφ), one_mul]
      field_simp
    _ ≤ _ := by simpa [gram, small, div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm]
        using mul_le_mul_of_nonneg_left hsum hpp.le

private theorem marked_discount (full : type_of% full_gram) {p : ℕ} (hp : p.Prime)
    {R C ell rad gain alpha : ℝ} (hR : 1 < R) (hrlog : Real.log R = rad * ell)
    (hEll : 176 ≤ ell) (hh : rad * ell ≤ 68)
    (hnGain : 0 ≤ gain) (hGain : gain ≤ 76/10000) (halpha : 0 ≤ alpha)
    (halpha' : alpha ≤ 1) (hcheck : 1481/1000 ≤ gain*176+(1-alpha)*(1232/100))
    (hG : (rad+gain)*ell ≤ gram (gramSupport R C))
    (hpR : (p : ℝ) < R) (hpz : 0.07*ell ≤ Real.log p) :
    alpha*(Real.log p/ell) ≤ (rad+76/10000)*(1+selbergCoeff (gramSupport R C) p) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have he : 0 < ell := by linarith
  have hrpos : 0 < rad*ell := hrlog ▸ Real.log_pos hR
  have hden : 0 < (rad+gain)*ell := by nlinarith only [hrpos,mul_nonneg hnGain he.le]
  have hx : 1232/100 ≤ Real.log p := by linarith only [hpz,hEll]
  have hp_big : (100001 : ℝ) ≤ p := by
    have hex : (100001 : ℝ) < Real.exp 12 := by interval_cert 28 16
    exact (hex.le.trans (Real.exp_le_exp.mpr (by linarith only [hx]))).trans_eq (Real.exp_log hpr)
  have hratio : (p : ℝ)/((p : ℝ)-1) ≤ 1.00001 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < p-1)]
    linarith
  have hup := (full (R/p) ((one_le_div hpr).mpr hpR.le)).2.1
  rw [Real.log_div (lt_trans zero_lt_one hR).ne' hpr.ne', hrlog] at hup
  have hsg : 0 ≤ gram (gramSupport (R/p) (R/p)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  let w := selbergCoeff (gramSupport R C) p
  have hbound : |w| * ((rad+gain)*ell) ≤ 1.00001*(rad*ell-Real.log p+1.48) :=
    (mul_le_mul_of_nonneg_left hG (abs_nonneg w)).trans
      ((primeCoeff_gram R C p hp hR).trans (mul_le_mul hratio hup hsg (by norm_num)))
  have hu : 1.00001*(rad*ell-Real.log p+1.48) ≤ rad*ell-Real.log p+1.481 := by
    linarith only [hh,hx]
  have hneg := mul_le_mul_of_nonneg_right (neg_le_abs w) hden.le
  have scaled : alpha*Real.log p ≤ ((rad+gain)*ell)*(1+w) := by
    nlinarith only [hneg.trans (hbound.trans hu), hcheck, mul_le_mul_of_nonneg_left hEll hnGain,
      mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr halpha')]
  have hn : 0 ≤ 1+w := nonneg_of_mul_nonneg_right
    ((mul_nonneg halpha (by linarith only [hx])).trans scaled) hden
  rw [← mul_div_assoc, div_le_iff₀ he, mul_right_comm]
  exact scaled.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_right hGain rad) he.le) hn)

/-- Rational hypotheses for releasing every marked term and paying the
main term with the frozen height. The parameters are fixed on a block. -/
def squareGramOK (s : AbelStep) (rad gain alpha : ℚ) : Bool :=
  decide (12/100 ≤ rad ∧ rad ≤ 38/100 ∧ 32/100 ≤ s.lo ∧ s.lo ≤ s.hi ∧
    s.hi ≤ 8/10 ∧ 0 ≤ s.height ∧ 0 ≤ gain ∧ gain ≤ 76/10000 ∧
    0 ≤ alpha ∧ alpha ≤ 1 ∧ 1481/1000 ≤ gain*176+(1-alpha)*(1232/100) ∧
    9*(tightRow.U-1/3)*(rad+76/10000)^2 ≤ (tightRow.U-s.hi)*alpha^2 ∧
    tightRow.U-s.lo ≤ s.height*(rad + gain))

private theorem discount_covers {A B C u t w alpha : ℝ} (halpha : 0 ≤ alpha)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : B ≤ C) (ht : 0 ≤ t)
    (hnum : u*A^2 ≤ B*alpha^2) (hw : alpha*t ≤ A*w) :
    u*t^2 ≤ C*w^2 := by
  apply le_of_mul_le_mul_left (a := A^2) _ (sq_pos_of_pos hA)
  calc
    _ = (u*A^2)*t^2 := by ring
    _ ≤ (B*alpha^2)*t^2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
    _ = B*(alpha*t)^2 := by ring
    _ ≤ C*(A*w)^2 := mul_le_mul hC (pow_le_pow_left₀ (by positivity) hw 2)
      (sq_nonneg _) (hB.trans hC)
    _ = _ := by ring

/-- Against the actual support, both the Gram term and every singleton
are paid by the frozen height in the indicated cells. -/
theorem squareGram_tariff (full : type_of% full_gram) (s : AbelStep)
    (rad cut gain alpha : ℚ)
    (slope : ∀ ell : ℝ, 339*(13/25) ≤ ell → ell ≤ 340*(13/25) →
      ((rad:ℝ)+gain)*ell ≤ gram
        (gramSupport (Real.exp ((rad:ℝ)*ell)) (Real.exp ((cut:ℝ)*ell))))
    (ok : squareGramOK s rad gain alpha = true) : SquareTariff tightRow s rad cut := by
  obtain ⟨hr0, hr1, hlo0, hmesh, hhi0, hh0, g0, g1, a0, a1, gc, hcurve0, hfee0⟩ :=
    of_decide_eq_true ok
  have cast_le (x y : ℚ) (h : x ≤ y) : (x:ℝ) ≤ (y:ℝ) := Rat.cast_le.mpr h
  have hr := cast_le _ _ hr0
  have hr' := cast_le _ _ hr1
  have hg := cast_le _ _ g0
  have hg' := cast_le _ _ g1
  have ha := cast_le _ _ a0
  have ha' := cast_le _ _ a1
  have hc' := cast_le _ _ gc
  have hlo := cast_le _ _ hlo0
  have hhi := cast_le _ _ hhi0
  have hh := cast_le _ _ hh0
  have hnum := cast_le _ _ hcurve0
  have hcap := cast_le _ _ hfee0
  have hU := cast_le _ _ (by decide +kernel : 94/100 ≤ tightRow.U)
  have hV := cast_le _ _ (by decide +kernel : 0 ≤ tightRow.V)
  push_cast at hr hr' hg hg' ha ha' hc' hlo hhi hh hnum hcap hU hV
  intro n hn hc q hq hstart
  let ell : ℝ := (tightRow.tau:ℝ)*logX n
  let k := tightRow.kernel n
  have helo : 339 ≤ logX n := by exact_mod_cast hc.1
  have hehi : logX n ≤ 340 := by exact_mod_cast hc.2 340 (by decide +kernel)
  have eform : ell = (13/25)*logX n := by
    dsimp [ell]; rw [show tightRow.tau = 13/25 by decide +kernel]; push_cast; rfl
  have he : 176 ≤ ell := by linarith only [eform, helo]
  have he' : ell ≤ 340*(13/25) := by linarith only [eform, hehi]
  have epos : 0 < ell := by linarith
  have hD : 1 < k.D := Real.one_lt_exp_iff.mpr epos
  have hlogD : Real.log k.D = ell := Real.log_exp _
  have logcut (u : ℚ) : Real.log (tightRow.cut n u) = (u:ℝ)*ell :=
    (Real.log_rpow (lt_trans zero_lt_one hD) _).trans (by rw [hlogD])
  let R := tightRow.cut n rad
  let C := tightRow.cut n cut
  let S := gramSupport R C
  have hR : 1 < R := Real.one_lt_rpow hD (by linarith)
  have hRlog : Real.log R = (rad:ℝ)*ell := logcut rad
  have hend : (rad:ℝ)*ell ≤ 68 := by
    have := mul_le_mul hr' he' epos.le (by norm_num : (0:ℝ) ≤ 38/100)
    linarith
  have hlow : 339*(13/25) ≤ ell := by linarith only [eform,helo]
  have hgram : ((rad:ℝ)+gain)*ell ≤ gram S := by
    have h := slope ell hlow he'
    have cut_exp (u : ℚ) : Real.exp ((u:ℝ)*ell) = tightRow.cut n u := by
      rw [← logcut]
      exact Real.exp_log (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _)
    simpa only [cut_exp] using h
  have hgpos : 0 < gram S :=
    lt_of_lt_of_le (mul_pos (by linarith only [hr,hg]) epos) hgram
  obtain ⟨hqhi,hprime⟩ := Nat.mem_primesBelow.mp hq
  have hqpos : (0:ℝ) < q := by exact_mod_cast hprime.pos
  let tq := Real.log q/ell
  have hqlo : (s.lo : ℝ) ≤ tq := by
    apply (le_div_iff₀ epos).mpr
    rw [← logcut]
    exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _) hstart
  have hqup : tq ≤ (s.hi:ℝ) := by
    apply (div_le_iff₀ epos).mpr
    rw [← logcut]
    exact (Real.log_lt_log hqpos (Nat.lt_ceil.mp hqhi)).le
  have hcurve : k.curve = 1 := by
    change (tightRow.curve:ℝ) = 1
    rw [show tightRow.curve = 1 by decide +kernel, Rat.cast_one]
  have hwq : k.w q = tq - k.V := by
    have hcoef : 1 ≤ 9*(k.U-1/3)*tq := by
      have hu : (94/100) ≤ k.U := hU
      nlinarith only [mul_le_mul (by linarith : (5:ℝ) ≤ 9*(k.U-1/3))
        (hlo.trans hqlo) (by norm_num : (0:ℝ) ≤ (32/100)) (by linarith : 0 ≤ 9*(k.U-1/3))]
    unfold Skeleton.Greaves.w
    rw [hlogD, hcurve, one_mul]
    change min k.W (min (tq-k.V) (9*(k.U-1/3)*tq^2)) = tq-k.V
    rw [min_eq_left (a := tq-k.V), min_eq_right]
    · change tq-k.V ≤ k.U-k.V
      have hu : (94/100) ≤ k.U := hU
      linarith only [hqup, hhi, hu]
    · change tq-k.V ≤ 9*(k.U-1/3)*tq^2
      have hv : 0 ≤ k.V := hV
      nlinarith only [hv, mul_le_mul_of_nonneg_right hcoef (by linarith only [hlo,hqlo] : 0 ≤ tq)]
  have hcoeff : k.W-k.w q = (tightRow.U:ℝ)-tq := by
    rw [hwq]; change k.U-k.V-(tq-k.V) = k.U-tq; ring
  have hzlog : Real.log k.z = 0.07*ell := by
    change Real.log (tightRow.cut n tightRow.a) = _
    rw [logcut, show tightRow.a = 0.07 by decide +kernel]; push_cast; rfl
  have bal : 1 = k.U+2*k.V := by
    change 1 = (tightRow.U:ℝ)+2*(tightRow.V:ℝ)
    exact_mod_cast (by decide +kernel : 1 = tightRow.U+2*tightRow.V)
  have noMarks (b : ℕ) : remainingMarks k q S b = 0 := by
    unfold remainingMarks
    apply sum_eq_zero
    intro p hp
    obtain ⟨hpmem,hpz,hpc⟩ := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpmem
    have px : 0.07*ell ≤ Real.log p := hzlog ▸ Real.log_le_log
      (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _) hpz
    have paid : k.w p ≤ (k.W-k.w q)*(1+(if p ∈ S then selbergCoeff S p else 0))^2 := by
      by_cases hs : p ∈ S
      · rw [if_pos hs]
        let tp := Real.log p/ell
        have htp : 0 ≤ tp := div_nonneg (by linarith only [he,px]) epos.le
        have hslope := marked_discount full hpp hR hRlog he hend hg hg' ha ha' hc' hgram
          (full_mem.mp (support_sub_full R C hs)).1 px
        have hd := discount_covers ha (by linarith only [hr] : (0:ℝ)<rad+(76/10000))
          (by linarith only [hU,hhi] : 0 ≤ (tightRow.U:ℝ)-s.hi)
          (by linarith only [hqup] : (tightRow.U:ℝ)-s.hi ≤ (tightRow.U:ℝ)-tq)
          htp hnum hslope
        have hw : k.w p ≤ k.curve*9*(k.U-1/3)*(Real.log p/Real.log k.D)^2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        rw [hcurve, one_mul, hlogD] at hw
        exact hcoeff ▸ hw.trans hd
      · rw [if_neg hs, add_zero, one_pow, mul_one]
        have h := twice_mark_weight_le k hD bal p q hpp.pos hprime.pos hpz hpc
        have hnon : 0 ≤ k.W-k.w q := sub_nonneg.mpr (min_le_left _ _)
        linarith
    rw [max_eq_left (sub_nonpos.mpr paid), zero_mul]
  change (k.W-k.w q)*(((1-(tightRow.delta:ℝ))*(2*n)/q)*(1/gram S)) +
    quotientTotal tightRow n q (remainingMarks k q S) ≤ _
  have hz : quotientTotal tightRow n q (remainingMarks k q S) = 0 := by
    simp [quotientTotal, weightedTotal, noMarks]
  rw [hz, add_zero, hcoeff, BandRow.unitMass, show tightRow.delta = 0 by decide +kernel]
  simp only [Rat.cast_zero, sub_zero, one_mul]
  change ((tightRow.U:ℝ)-tq)*(2*n/q*(1/gram S)) ≤ 2*n/ell*s.height/q
  have hprice : ((tightRow.U:ℝ)-tq)*ell ≤ s.height*gram S := by
    have hn' := mul_le_mul_of_nonneg_left hgram hh
    nlinarith only [hn', mul_le_mul_of_nonneg_right
      (by linarith only [hcap,hqlo] :
        (tightRow.U:ℝ)-tq ≤ s.height*((rad:ℝ)+gain)) epos.le]
  field_simp [hqpos.ne', epos.ne', hgpos.ne']
  nlinarith only [hprice]

#print axioms primeCoeff_gram
#print axioms squareGram_tariff

end
end LegendreP2.Proofs.G28
