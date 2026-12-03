import LegendreP2.Proofs.Q7.PairCheck

/-! Q7 · soundness of the pair-fee checker, part 1: the cell sieve price.

`cell_sieve`: if the block constants pass `PQData.ok` and the cell `[u,v)` passes `priceOK`, then
for every window `n` of the row, every exterior `q ∈ [D^t, D^{t1})` and every `p < D^v`,
  `quotientTotal r n (q*p) (sift · q) ≤ ((1-δ)2n/(qp)) · (cellPrice v / ℓ)`,   `ℓ = τ·logX n`.
(PairSieve/PairPrice with `R = D^{r'}`, `C = D^{min(t,r')}`, `F = 1/2`.) -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton LegendreP2.Interval Finset
open LegendreP2.Proofs.Q5.RestrictedCheck (FloorOK TierQ exp_lo)
open LegendreP2.Proofs.G28 (quotientTotal)
noncomputable section

/-- Row facts used by every cell. -/
structure RowFacts (r : BandRow) (hiL : ℚ) (n : ℕ) : Prop where
  hn : 1 ≤ n
  tau : 0 < r.tau
  lo : 0 < r.lo
  hi : r.hi = some hiL
  delta : 0 < r.delta ∧ r.delta ≤ 1/2
  contains : r.Contains (logX n)

theorem RowFacts.ell_lo {r : BandRow} {hiL : ℚ} {n : ℕ} (h : RowFacts r hiL n) :
    ((ellLo r : ℚ) : ℝ) ≤ (r.tau:ℝ) * logX n := by
  unfold ellLo
  push_cast
  exact mul_le_mul_of_nonneg_left h.contains.1 (by exact_mod_cast h.tau.le)

theorem RowFacts.ell_hi {r : BandRow} {hiL : ℚ} {n : ℕ} (h : RowFacts r hiL n) :
    (r.tau:ℝ) * logX n ≤ ((r.tau*hiL : ℚ) : ℝ) := by
  have := h.contains.2 hiL (by rw [h.hi]; rfl)
  push_cast
  exact mul_le_mul_of_nonneg_left this (by exact_mod_cast h.tau.le)

theorem RowFacts.ell_pos {r : BandRow} {hiL : ℚ} {n : ℕ} (h : RowFacts r hiL n) :
    0 < (r.tau:ℝ) * logX n := by
  have : (0:ℝ) < ((ellLo r : ℚ) : ℝ) := by
    unfold ellLo; push_cast
    exact mul_pos (by exact_mod_cast h.tau) (by exact_mod_cast h.lo)
  exact this.trans_le h.ell_lo

theorem RowFacts.base {r : BandRow} {hiL : ℚ} {n : ℕ} (h : RowFacts r hiL n) :
    1 < (r.kernel n).D := by
  change 1 < Real.exp ((r.tau:ℝ) * logX n)
  exact Real.one_lt_exp_iff.mpr h.ell_pos

theorem cut_eq (r : BandRow) (n : ℕ) (e : ℚ) :
    r.cut n e = Real.exp ((e:ℝ) * ((r.tau:ℝ) * logX n)) := by
  rw [G25.cut_exponential]; ring_nf

theorem exp_half_logX (n : ℕ) (hn : 1 ≤ n) : Real.exp (logX n / 2) = n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold logX
  rw [show ((n:ℝ))^2 = n*n by ring, Real.log_mul hn'.ne' hn'.ne',
    show (Real.log n + Real.log n)/2 = Real.log n by ring, Real.exp_log hn']

theorem exp_nine_le : Real.exp 9 ≤ 8104 := by
  have h := (Q5.RestrictedCheck.exp_hi 20 9)
  have hc : (expPoint 20 9).hi ≤ 8104 := by decide +kernel
  have : (((expPoint 20 9).hi : ℚ) : ℝ) ≤ 8104 := by exact_mod_cast hc
  push_cast at h
  linarith

theorem pow_gap (m : ℕ) (hm : 1 ≤ m) : (8104:ℝ)^m + 1 ≤ 10000^m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0; norm_num
    · have := ih hk
      have p0 : (0:ℝ) ≤ 8104^k := by positivity
      rw [pow_succ, pow_succ]
      nlinarith

/-- `R + 1 ≤ 10⁴^{K+1}` from an exponent cap `x ≤ 9(K+1)`. -/
theorem exp_cap (x : ℝ) (K : ℕ) (hx : x ≤ 9*((K:ℝ)+1)) : Real.exp x + 1 ≤ (10000:ℝ)^(K+1) := by
  have h1 : Real.exp x ≤ Real.exp 9 ^ (K+1) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have h2 : Real.exp 9 ^ (K+1) ≤ (8104:ℝ)^(K+1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_nine_le _
  linarith [pow_gap (K+1) (by omega)]

theorem quotientTotal_nonneg (r : BandRow) (n d : ℕ) (top : ℝ) :
    0 ≤ quotientTotal r n d (fun b => siftIndicator b top) := by
  unfold G28.quotientTotal weightedTotal
  apply sum_nonneg
  intro m _
  apply mul_nonneg (G25.weight_nonneg n r.delta m)
  dsimp only
  split
  · unfold siftIndicator; split <;> norm_num
  · exact le_refl 0

theorem pickAnchor_mem (l : List (ℚ × ℚ)) (rp : ℚ) (acc : ℚ × ℚ) :
    pickAnchor l rp acc = acc ∨ pickAnchor l rp acc ∈ l := by
  induction l generalizing acc with
  | nil => left; rfl
  | cons a as ih =>
    simp only [pickAnchor]
    rcases ih (if a.1 ≤ rp then a else acc) with h | h
    · rw [h]; split
      · right; simp
      · left; rfl
    · right; exact List.mem_cons_of_mem _ h

theorem anchorOf_mem (B : PQData) (rp : ℚ) (h : B.anchors ≠ []) : anchorOf B rp ∈ B.anchors := by
  unfold anchorOf
  rcases pickAnchor_mem B.anchors rp (B.anchors.headD (1,0)) with e | e
  · rw [e]
    cases hl : B.anchors with
    | nil => exact absurd hl h
    | cons a as => simp
  · exact e

/-- Facts extracted from `PQData.ok`. -/
theorem PQData.ok_facts {r : BandRow} {hiL : ℚ} {B : PQData} (h : B.ok r hiL = true) :
    (0 < B.t ∧ B.t < B.t1 ∧ TierQ (B.t*ellLo r) B.E ∧
    1 < (expPoint 16 (B.t*ellLo r)).lo ∧
    (expPoint 16 (B.t*ellLo r)).lo ≤ B.I*((expPoint 16 (B.t*ellLo r)).lo - 1) ∧
    FloorOK B.rmin (ellLo r) B.X B.eps ∧ 0 < B.rmin ∧
    1 ≤ B.N0 ∧ (B.N0:ℚ) ≤ (expPoint 16 (B.rmin*ellLo r)).lo ∧
    phaseConst B.K B.N0 ≤ B.Ph ∧ B.anchors ≠ []) ∧
    ∀ a ∈ B.anchors, 0 < a.1 ∧ a.1 ≤ B.t*(expPoint B.lp a.2).lo := by
  unfold PQData.ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

/-- **Cell sieve price.** -/
theorem cell_sieve (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hiL : ℚ} {n : ℕ}
    (hr : RowFacts r hiL n) {B : PQData} (hok : B.ok r hiL = true) (v : ℚ)
    (hp : priceOK r hiL B v = true) (q p : ℕ) (hq0 : 0 < q) (hp0 : 0 < p)
    (hqt : r.cut n B.t ≤ q) (hqt1 : (q:ℝ) < r.cut n B.t1) (hpv : (p:ℝ) < r.cut n v) :
    quotientTotal r n (q*p) (fun b => siftIndicator b q) ≤
      ((1-(r.delta:ℝ))*(2*n)/((q*p:ℕ):ℝ)) * ((cellPrice r hiL B v : ℝ) / ((r.tau:ℝ) * logX n)) := by
  obtain ⟨⟨ht0, htt1, tier, hy1, hyI, floor, hrmin0, hN01, hN0, hPh, hne⟩, hanch⟩ :=
    PQData.ok_facts hok
  simp only [priceOK, decide_eq_true_eq] at hp
  obtain ⟨hrp0, hrmin, hden0, hcap⟩ := hp
  set ℓ : ℝ := (r.tau:ℝ) * logX n with hℓ
  have hℓ0 : 0 < ℓ := hr.ell_pos
  have hlo := hr.ell_lo
  have hhi := hr.ell_hi
  have hlo0 : (0:ℝ) < ((ellLo r : ℚ):ℝ) := by
    unfold ellLo; push_cast; exact mul_pos (by exact_mod_cast hr.tau) (by exact_mod_cast hr.lo)
  set rp := rOf r B v with hrpdef
  have hrp0' : (0:ℝ) < rp := by exact_mod_cast hrp0
  set R : ℝ := Real.exp (rp*ℓ) with hRdef
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr (mul_pos hrp0' hℓ0)
  -- Gram floor of the pair square, both cases
  set gd := cellGram r B rp with hgd
  have hfl : ((rp:ℝ))*ℓ + B.X ≤ gram (gramSupport R R) :=
    floor_mono floor hrmin0 hrmin hlo0.le hlo
  obtain ⟨C, hCq, hG⟩ : ∃ C : ℝ, C ≤ q ∧ (gd.1:ℝ)*ℓ + gd.2 ≤ gram (gramSupport R C) := by
    by_cases hcase : rp ≤ B.t
    · refine ⟨R, ?_, ?_⟩
      · refine le_trans ?_ hqt
        rw [cut_eq, hRdef]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hcase) hℓ0.le)
      · have : gd = (rp, B.X) := by rw [hgd]; unfold cellGram; rw [if_pos hcase]
        rw [this]; exact hfl
    · push_neg at hcase
      refine ⟨Real.exp ((B.t:ℝ)*ℓ), ?_, ?_⟩
      · rw [cut_eq] at hqt; exact hqt
      · obtain ⟨hra0, hra⟩ := hanch _ (anchorOf_mem B rp hne)
        set ra := (anchorOf B rp).1
        set la := (anchorOf B rp).2
        have hra' : (ra:ℝ) ≤ B.t * Real.exp la := by
          have e := exp_lo B.lp la
          have h1 : (ra:ℝ) ≤ B.t * ((expPoint B.lp la).lo : ℝ) := by exact_mod_cast hra
          exact h1.trans (mul_le_mul_of_nonneg_left e (by exact_mod_cast ht0.le))
        have tw := tangent_witness (t := (B.t:ℝ)) (ra := ra) (la := la) (rp := rp)
          (by exact_mod_cast hra0.le) hra' (by exact_mod_cast ht0.le) (by exact_mod_cast hra0)
        have hlam : (rp:ℝ) ≤ B.t * Real.exp (((la + (rp - ra)/ra : ℚ) : ℝ)) := by
          push_cast; exact tw
        have sl := slab_lower_gen pe rp B.t (ellLo r) (la + (rp - ra)/ra) B.E B.I B.X ht0 hcase.le
          (by unfold ellLo; exact mul_pos hr.tau hr.lo) tier hlam hy1 hyI ℓ hlo hfl
        have : gd = (rp - B.I*(rp*(la + (rp - ra)/ra) - (rp - B.t) +
            (rp - B.t)*(B.E/(B.t*ellLo r)^3)),
            B.X - B.I*(37/25)*((la + (rp - ra)/ra) + B.E/(B.t*ellLo r)^3)) := by
          rw [hgd]; unfold cellGram; rw [if_neg (not_le.mpr hcase)]
        rw [this]; exact sl
  -- the denominator
  set den := cellDen r hiL B v with hdendef
  have hden0' : (0:ℝ) < den := by exact_mod_cast hden0
  have hdenle : (den:ℝ)*ℓ ≤ (gd.1:ℝ)*ℓ + gd.2 := by
    have h1 : den ≤ gd.1 + min (gd.2/ellLo r) (gd.2/(r.tau*hiL)) := by
      rw [hdendef]; unfold cellDen; exact rndDown_le _
    have h1' : (den:ℝ) ≤ gd.1 + min ((gd.2:ℝ)/((ellLo r:ℚ):ℝ)) ((gd.2:ℝ)/((r.tau*hiL:ℚ):ℝ)) := by
      have := (Rat.cast_le (K := ℝ)).mpr h1
      push_cast at this ⊢; exact this
    have hmin : min ((gd.2:ℝ)/((ellLo r:ℚ):ℝ)) ((gd.2:ℝ)/((r.tau*hiL:ℚ):ℝ)) ≤ (gd.2:ℝ)/ℓ := by
      rcases le_total 0 (gd.2:ℝ) with hd | hd
      · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hd hℓ0 hhi)
      · refine (min_le_left _ _).trans ?_
        rw [div_le_div_iff₀ hlo0 hℓ0]
        nlinarith
    have := mul_le_mul_of_nonneg_right (show (den:ℝ) ≤ gd.1 + (gd.2:ℝ)/ℓ by linarith) hℓ0.le
    rw [add_mul, div_mul_cancel₀ _ hℓ0.ne'] at this
    exact this
  set Gl : ℝ := den*ℓ
  have hGl : 0 < Gl := mul_pos hden0' hℓ0
  -- geometry: R²·qp ≤ n
  have hq' : (0:ℝ) < q := by exact_mod_cast hq0
  have hp' : (0:ℝ) < p := by exact_mod_cast hp0
  have hsize : R^2 * ((q*p:ℕ):ℝ) ≤ 2*n*(1/2:ℝ) := by
    have hsum : ((2*rp + B.t1 + v : ℚ):ℝ) = 1/(2*(r.tau:ℝ)) := by
      have : 2*rp + B.t1 + v = 1/(2*r.tau) := by rw [hrpdef]; unfold rOf; ring
      rw [this]; push_cast; ring
    have hsum' : (2*(rp:ℝ) + B.t1 + v) = 1/(2*(r.tau:ℝ)) := by
      have := hsum; push_cast at this; exact this
    have hτ : (r.tau:ℝ) ≠ 0 := by exact_mod_cast hr.tau.ne'
    have e1 : R^2 * (r.cut n B.t1 * r.cut n v) = n := by
      rw [sq, cut_eq, cut_eq, hRdef, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← exp_half_logX n hr.hn]
      congr 1
      calc (rp:ℝ)*ℓ + (rp:ℝ)*ℓ + ((B.t1:ℝ)*((r.tau:ℝ)*logX n) + (v:ℝ)*((r.tau:ℝ)*logX n))
          = (2*(rp:ℝ) + B.t1 + v)*((r.tau:ℝ)*logX n) := by rw [hℓ]; ring
        _ = 1/(2*(r.tau:ℝ))*((r.tau:ℝ)*logX n) := by rw [hsum']
        _ = logX n / 2 := by field_simp
    have hqp : ((q*p:ℕ):ℝ) ≤ r.cut n B.t1 * r.cut n v := by
      push_cast; exact mul_le_mul hqt1.le hpv.le hp'.le (by rw [cut_eq]; positivity)
    calc R^2 * ((q*p:ℕ):ℝ) ≤ R^2 * (r.cut n B.t1 * r.cut n v) :=
          mul_le_mul_of_nonneg_left hqp (by positivity)
      _ = n := e1
      _ = 2*n*(1/2:ℝ) := by ring
  have hN0R : (B.N0:ℝ) ≤ R := by
    have e := exp_lo 16 (B.rmin*ellLo r)
    have h1 : (B.N0:ℝ) ≤ ((expPoint 16 (B.rmin*ellLo r)).lo : ℝ) := by exact_mod_cast hN0
    refine h1.trans (e.trans ?_)
    push_cast
    exact Real.exp_le_exp.mpr (mul_le_mul (by exact_mod_cast hrmin) hlo
      (by exact_mod_cast hlo0.le) hrp0'.le)
  have hKR : R + 1 ≤ (10000:ℝ)^(B.K+1) := by
    apply exp_cap
    have hc' : ((rp * (r.tau*hiL) : ℚ):ℝ) ≤ ((9*(B.K+1:ℚ) : ℚ):ℝ) := by exact_mod_cast hcap
    push_cast at hc'
    have : (rp:ℝ)*ℓ ≤ (rp:ℝ)*((r.tau:ℝ)*hiL) := by
      apply mul_le_mul_of_nonneg_left _ hrp0'.le; push_cast at hhi; exact hhi
    linarith
  have hqpos : 0 < q*p := Nat.mul_pos hq0 hp0
  have hdh : (r.delta:ℝ) ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr.delta.2
    push_cast at h; exact h
  have sieve := pairSieve_scalar r n (q*p) q R C Gl (1/2) B.K B.N0
    (by have := hr.hn; omega) hqpos ⟨by exact_mod_cast hr.delta.1, hdh⟩
    hR1 hCq hGl (hdenle.trans hG) (by norm_num) hsize (by exact_mod_cast hN01) hN0R hKR
  -- compare with the price
  have hδ0 : (0:ℝ) < r.delta := by exact_mod_cast hr.delta.1
  have hδ1 : (0:ℝ) < 1 - r.delta := by linarith
  have hPh : (phaseConst B.K B.N0 : ℝ) ≤ B.Ph := by exact_mod_cast hPh
  have hPh0 : (0:ℝ) ≤ phaseConst B.K B.N0 := by
    have : 0 ≤ phaseConst B.K B.N0 := by
      unfold phaseConst Q5.PhaseUniform.rho Q5.PhaseUniform.c0 Q5.PhaseUniform.c1
        Q5.PhaseUniform.c2; positivity
    exact_mod_cast this
  have hprice : (1/Gl + (1/2:ℝ)^2 * (phaseConst B.K B.N0 : ℝ) /
      (4*r.delta*(1-r.delta)*Gl^2)) ≤ (cellPrice r hiL B v : ℝ) / ℓ := by
    have hP := le_rndUp (1/den + (1/4)*B.Ph/(4*r.delta*(1-r.delta)*den^2*ellLo r))
    have hP' : ((1/den + (1/4)*B.Ph/(4*r.delta*(1-r.delta)*den^2*ellLo r) : ℚ) : ℝ) ≤
        (cellPrice r hiL B v : ℝ) := by
      unfold cellPrice; rw [← hdendef]; exact_mod_cast hP
    push_cast at hP'
    rw [le_div_iff₀ hℓ0]
    have t1 : 1/Gl * ℓ = 1/(den:ℝ) := by
      simp only [Gl]; field_simp
    have t2 : (1/2:ℝ)^2 * (phaseConst B.K B.N0 : ℝ) / (4*r.delta*(1-r.delta)*Gl^2) * ℓ ≤
        (1/4)*(B.Ph:ℝ)/(4*r.delta*(1-r.delta)*den^2*((ellLo r:ℚ):ℝ)) := by
      have e : (1/2:ℝ)^2 * (phaseConst B.K B.N0 : ℝ) / (4*r.delta*(1-r.delta)*Gl^2) * ℓ =
          (1/4)*(phaseConst B.K B.N0 : ℝ)/(4*r.delta*(1-r.delta)*den^2*ℓ) := by
        simp only [Gl]; field_simp; ring
      rw [e]
      apply div_le_div₀ (mul_nonneg (by norm_num) (hPh0.trans hPh))
        (mul_le_mul_of_nonneg_left hPh (by norm_num))
        (by positivity)
      exact mul_le_mul_of_nonneg_left hlo (by positivity)
    rw [add_mul, t1]
    push_cast at t2 ⊢
    linarith
  refine sieve.trans (mul_le_mul_of_nonneg_left hprice (by positivity))

end
end LegendreP2.Proofs.Q7
