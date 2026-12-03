import LegendreP2.Proofs.Q7.PairSieve
import LegendreP2.Proofs.Q5.RestrictedCheck
import LegendreP2.Proofs.G28.SquarePrice

/-! Q7 · scalar ingredients of the pair price (all parameters general).

1. `phase_ceil_le`, `pairSieve_scalar`: the pair sieve of `PairSieve` with a Gram floor `Gl`, the
   size condition `R²·d ≤ 2n·F` and the uniform phase constant
   `phaseConst K N0 = ρ^{2K}(c₀ + c₁/N0 + c₂/N0²)(1+1/N0)⁴` (valid for `N0 ≤ R`, `R+1 ≤ 10⁴^{K+1}`):
      `quotientTotal r n d (sift · top) ≤ ((1-δ)2n/d)·(1/Gl + F²·Ph/(4δ(1-δ)Gl²))`.
2. Gram floors for the pair square `G(e^{rℓ}, e^{cℓ})`:
   `floor_mono` (full support, FloorOK at any smaller exponent) and `slab_lower_gen` (Q5 slab_lower
   with the log witness given as a real inequality `r ≤ c·e^λ`), plus `tangent_witness`
   (`r_a ≤ c·e^{λ_a}` ⇒ `r ≤ c·e^{λ_a + (r-r_a)/r_a}` for every `r`: one exp check per anchor).
3. `weight_le` (Greaves weight ≤ its rational value at the right end of a cell) and
   `coeff_le` (|λ_p| of a restricted Selberg square, G28.primeCoeff_gram + G13.full_gram). -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
open LegendreP2.Proofs.Q5.PhaseUniform (rho c0 c1 c2 phaseCostU)
open LegendreP2.Proofs.Q5.RestrictedCheck (FloorOK floor_sound TierQ tier_of infl_le exp_lo)
noncomputable section

/-! ### 1. Scalar pair sieve -/

def phaseConst (K N0 : ℕ) : ℚ :=
  rho^(2*K) * (c0 + c1/N0 + c2/(N0:ℚ)^2) * (1 + 1/(N0:ℚ))^4

theorem phase_ceil_le (R : ℝ) (K N0 : ℕ) (h1 : 1 ≤ N0) (hR : (N0:ℝ) ≤ R)
    (hK : R + 1 ≤ (10000:ℝ)^(K+1)) :
    (phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4 ≤ (phaseConst K N0 : ℝ) * R^4 := by
  have hN0 : (1:ℝ) ≤ N0 := by exact_mod_cast h1
  have hR0 : 0 < R := by linarith
  set N := ⌈R⌉₊ with hNdef
  have hNR : R ≤ N := Nat.le_ceil R
  have hNlt : (N:ℝ) < R + 1 := Nat.ceil_lt_add_one hR0.le
  have hN0N : N0 ≤ N := by exact_mod_cast hR.trans hNR
  have hNpos : 0 < N := lt_of_lt_of_le (by omega) hN0N
  have hlog : Nat.log 10000 N ≤ K := by
    have hlt : N < 10000^(K+1) := by
      have : (N:ℝ) < (10000:ℝ)^(K+1) := hNlt.trans_le hK
      exact_mod_cast this
    have := Nat.log_lt_of_lt_pow hNpos.ne' hlt
    omega
  have rho1 : (1:ℚ) ≤ rho := by unfold rho; norm_num
  have hpow : rho^(2*Nat.log 10000 N) ≤ rho^(2*K) :=
    pow_le_pow_right₀ rho1 (by omega)
  have hN0q : (1:ℚ) ≤ N0 := by exact_mod_cast h1
  have hNq : (N0:ℚ) ≤ N := by exact_mod_cast hN0N
  have hc : c0 + c1/N + c2/(N:ℚ)^2 ≤ c0 + c1/N0 + c2/(N0:ℚ)^2 := by
    have a1 : c1/(N:ℚ) ≤ c1/N0 := div_le_div_of_nonneg_left (by unfold c1; norm_num)
      (by linarith) hNq
    have a2 : c2/(N:ℚ)^2 ≤ c2/(N0:ℚ)^2 := div_le_div_of_nonneg_left (by unfold c2; norm_num)
      (by positivity) (pow_le_pow_left₀ (by linarith) hNq 2)
    linarith
  have hc0 : 0 ≤ c0 + c1/N + c2/(N:ℚ)^2 := by unfold c0 c1 c2; positivity
  have hcost : phaseCostU N ≤ rho^(2*K) * (c0 + c1/N0 + c2/(N0:ℚ)^2) := by
    unfold phaseCostU
    exact mul_le_mul hpow hc hc0 (by positivity)
  have hcostR : (phaseCostU N : ℝ) ≤ ((rho^(2*K) * (c0 + c1/N0 + c2/(N0:ℚ)^2) : ℚ) : ℝ) := by
    exact_mod_cast hcost
  have hpos : 0 ≤ (phaseCostU N : ℝ) := by
    have : 0 ≤ phaseCostU N := by unfold phaseCostU; unfold rho; positivity
    exact_mod_cast this
  have h4 : ((N:ℕ):ℝ)^4 ≤ R^4 * (1 + 1/(N0:ℝ))^4 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have : R + 1 ≤ R * (1 + 1/(N0:ℝ)) := by
      rw [mul_add, mul_one, mul_one_div]
      have : 1 ≤ R / N0 := (one_le_div (by linarith)).mpr hR
      linarith
    linarith
  calc (phaseCostU N : ℝ) * ((N:ℕ):ℝ)^4
      ≤ ((rho^(2*K) * (c0 + c1/N0 + c2/(N0:ℚ)^2) : ℚ) : ℝ) * (R^4 * (1 + 1/(N0:ℝ))^4) :=
        mul_le_mul hcostR h4 (by positivity) (le_trans hpos hcostR)
    _ = (phaseConst K N0 : ℝ) * R^4 := by
        unfold phaseConst; push_cast; ring

/-- **Pair sieve, scalar form.** -/
theorem pairSieve_scalar (r : BandRow) (n d : ℕ) (top R C Gl F : ℝ) (K N0 : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hδ : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R)
    (hCt : C ≤ top) (hGl : 0 < Gl) (hG : Gl ≤ gram (gramSupport R C)) (hF : 0 ≤ F)
    (hsize : R^2 * d ≤ 2*n*F) (h1 : 1 ≤ N0) (hN0 : (N0:ℝ) ≤ R)
    (hK : R + 1 ≤ (10000:ℝ)^(K+1)) :
    quotientTotal r n d (fun b => siftIndicator b top) ≤
      ((1-(r.delta:ℝ))*(2*n)/d) *
        (1/Gl + F^2 * (phaseConst K N0 : ℝ) / (4*r.delta*(1-r.delta)*Gl^2)) := by
  have base := pairSieve r n d top R C hn hd hδ hR hCt
  set G := gram (gramSupport R C)
  have hG0 : 0 < G := hGl.trans_le hG
  have ph := phase_ceil_le R K N0 h1 hN0 hK
  set Ph : ℝ := (phaseConst K N0 : ℝ)
  have hPh : 0 ≤ Ph := by
    have : 0 ≤ phaseConst K N0 := by unfold phaseConst rho c0 c1 c2; positivity
    have h' : (0:ℝ) ≤ (phaseConst K N0 : ℝ) := by exact_mod_cast this
    exact h'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hδ1 : 0 < 1 - (r.delta:ℝ) := by linarith [hδ.2]
  -- R^4 ≤ (2nF)²/d²
  have hR4 : R^4 ≤ (2*n*F)^2 / (d:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ R^2 * d := by positivity
    have := pow_le_pow_left₀ h0 hsize 2
    nlinarith
  have t2 : ((d:ℝ)/(4*r.delta*(2*n))) * ((phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4) / G^2 ≤
      ((1-(r.delta:ℝ))*(2*n)/d) * (F^2 * Ph / (4*r.delta*(1-r.delta)*Gl^2)) := by
    have hδ0 : (0:ℝ) < r.delta := hδ.1
    have hA : 0 ≤ (d:ℝ)/(4*r.delta*(2*n)) := by positivity
    have e1 : ((d:ℝ)/(4*r.delta*(2*n))) * ((phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4) / G^2 ≤
        ((d:ℝ)/(4*r.delta*(2*n))) * (Ph * ((2*n*F)^2 / (d:ℝ)^2)) / Gl^2 := by
      apply div_le_div₀ (mul_nonneg hA (mul_nonneg hPh (by positivity))) _ (by positivity)
        (pow_le_pow_left₀ hGl.le hG 2)
      apply mul_le_mul_of_nonneg_left _ hA
      exact ph.trans (mul_le_mul_of_nonneg_left hR4 hPh)
    refine e1.trans (le_of_eq ?_)
    field_simp
  have t1 : ((1-(r.delta:ℝ))*(2*n)/d) * (1/G) ≤ ((1-(r.delta:ℝ))*(2*n)/d) * (1/Gl) :=
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hGl hG) (by positivity)
  calc _ ≤ _ := base
    _ ≤ ((1-(r.delta:ℝ))*(2*n)/d) * (1/Gl) +
        ((1-(r.delta:ℝ))*(2*n)/d) * (F^2 * Ph / (4*r.delta*(1-r.delta)*Gl^2)) := add_le_add t1 t2
    _ = _ := by ring

/-! ### 2. Gram floors of the pair square -/

theorem floor_mono {r0 r lo X eps : ℚ} (h : FloorOK r0 lo X eps) (hr0 : 0 < r0) (hr : r0 ≤ r)
    (hlo : (0:ℝ) ≤ lo) {ℓ : ℝ} (hl : (lo:ℝ) ≤ ℓ) :
    (r:ℝ)*ℓ + X ≤ gram (gramSupport (Real.exp (r*ℓ)) (Real.exp (r*ℓ))) := by
  have hr0' : (0:ℝ) < r0 := by exact_mod_cast hr0
  have hrr : (r0:ℝ) ≤ r := by exact_mod_cast hr
  have hℓ : 0 ≤ ℓ := hlo.trans hl
  set ℓ' : ℝ := r*ℓ/r0
  have hl' : (lo:ℝ) ≤ ℓ' := by
    rw [le_div_iff₀ hr0']
    nlinarith
  have f := floor_sound h hr0.le hlo hl'
  have e : (r0:ℝ)*ℓ' = r*ℓ := by simp only [ℓ']; field_simp
  rw [e] at f
  exact f

/-- One exp evaluation at an anchor gives a log witness for every exponent (log is concave). -/
theorem tangent_witness {t ra la rp : ℝ} (hra : 0 ≤ ra) (hanchor : ra ≤ t * Real.exp la)
    (ht : 0 ≤ t) (hrapos : 0 < ra) :
    rp ≤ t * Real.exp (la + (rp - ra)/ra) := by
  rw [Real.exp_add, ← mul_assoc]
  have e1 := Real.add_one_le_exp ((rp - ra)/ra)
  have e0 := Real.exp_pos ((rp - ra)/ra)
  have : rp = ra * ((rp - ra)/ra + 1) := by field_simp; ring
  calc rp = ra * ((rp - ra)/ra + 1) := this
    _ ≤ ra * Real.exp ((rp - ra)/ra) := mul_le_mul_of_nonneg_left e1 hra
    _ ≤ t * Real.exp la * Real.exp ((rp - ra)/ra) := mul_le_mul_of_nonneg_right hanchor e0.le

/-- Q5 `slab_lower` with the log witness as a real inequality and the full floor supplied. -/
theorem slab_lower_gen (h : LegendreInputs.PrimeEstimates) (r c lo lam E I X : ℚ)
    (hc : 0 < c) (hcr : c ≤ r) (hlo : 0 < lo) (tier : TierQ (c*lo) E)
    (hlam : (r:ℝ) ≤ c * Real.exp lam)
    (hy1 : 1 < (LegendreP2.Interval.expPoint 16 (c*lo)).lo)
    (hyI : (LegendreP2.Interval.expPoint 16 (c*lo)).lo ≤
      I * ((LegendreP2.Interval.expPoint 16 (c*lo)).lo - 1))
    (ℓ : ℝ) (hl : (lo:ℝ) ≤ ℓ)
    (hfl : (r:ℝ)*ℓ + X ≤ gram (gramSupport (Real.exp (r*ℓ)) (Real.exp (r*ℓ)))) :
    ((r - I*(r*lam - (r-c) + (r-c)*(E/(c*lo)^3)) : ℚ) : ℝ)*ℓ +
      ((X - I*(37/25)*(lam + E/(c*lo)^3) : ℚ) : ℝ) ≤
      gram (gramSupport (Real.exp (r*ℓ)) (Real.exp (c*ℓ))) := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hcr' : (c:ℝ) ≤ r := by exact_mod_cast hcr
  have hlo' : (0:ℝ) < lo := by exact_mod_cast hlo
  have hℓ : 0 < ℓ := hlo'.trans_le hl
  have ha0 : 0 < (c:ℝ)*ℓ := mul_pos hc' hℓ
  have hab : (c:ℝ)*ℓ ≤ r*ℓ := mul_le_mul_of_nonneg_right hcr' hℓ.le
  have hcl : (c:ℝ)*lo ≤ c*ℓ := mul_le_mul_of_nonneg_left hl hc'.le
  have ta : Q5.RestrictedGram.Tier ((c:ℝ)*ℓ) E := tier_of tier (by push_cast; exact hcl)
  have E0 := ta.pos.2
  have core := Q5.RestrictedGram.lower_core h (Real.exp (r*ℓ)) (Real.exp (c*ℓ)) (c*ℓ) (r*ℓ) E ta
    hab le_rfl (Real.exp_le_exp.mpr hab) le_rfl
  have lam' : Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) ≤ lam := by
    rw [← Real.log_div (ne_of_gt (ha0.trans_le hab)) ha0.ne']
    have hba : (r:ℝ)*ℓ/(c*ℓ) = (r:ℝ)/c := by field_simp
    rw [hba, Real.log_le_iff_le_exp (div_pos (hc'.trans_le hcr') hc'), div_le_iff₀ hc']
    linarith
  have infl : Real.exp ((c:ℝ)*ℓ)/(Real.exp ((c:ℝ)*ℓ)-1) ≤ I := by
    apply infl_le hy1 _ hyI
    have e := exp_lo 16 (c*lo)
    push_cast at e
    exact e.trans (Real.exp_le_exp.mpr hcl)
  set ε : ℝ := (E:ℝ)/((c:ℝ)*lo)^3 with hε
  have epsb : (E:ℝ)/((c:ℝ)*ℓ)^3 ≤ ε :=
    div_le_div_of_nonneg_left E0 (by positivity) (pow_le_pow_left₀ (by positivity) hcl 3)
  have Lreal0 := Q5.RestrictedCheck.loss_nonneg ha0 hab
  have lam0 : 0 ≤ Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) := by
    have := Real.log_le_log ha0 hab; linarith
  have e0 : 0 ≤ (E:ℝ)/((c:ℝ)*ℓ)^3 := div_nonneg E0 (by positivity)
  have Lq : (r:ℝ)*ℓ*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ)) - ((r:ℝ)*ℓ - c*ℓ) +
      ((r:ℝ)*ℓ - c*ℓ)*((E:ℝ)/((c:ℝ)*ℓ)^3) +
      1.48*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) + (E:ℝ)/((c:ℝ)*ℓ)^3) ≤
      ℓ*((r:ℝ)*lam - (r-c) + (r-c)*ε) + 1.48*((lam:ℝ) + ε) := by
    have t1 := mul_le_mul_of_nonneg_left lam' (mul_pos (hc'.trans_le hcr') hℓ).le
    have t2 := mul_le_mul_of_nonneg_left epsb (sub_nonneg.mpr hab)
    nlinarith
  have Lnn : 0 ≤ (r:ℝ)*ℓ*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ)) - ((r:ℝ)*ℓ - c*ℓ) +
      ((r:ℝ)*ℓ - c*ℓ)*((E:ℝ)/((c:ℝ)*ℓ)^3) +
      1.48*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) + (E:ℝ)/((c:ℝ)*ℓ)^3) := by
    have : 0 ≤ ((r:ℝ)*ℓ - c*ℓ)*((E:ℝ)/((c:ℝ)*ℓ)^3) := mul_nonneg (sub_nonneg.mpr hab) e0
    nlinarith
  have hI0 : (0:ℝ) ≤ I := (zero_le_one.trans (Q5.RestrictedGram.inflate_ge ha0)).trans infl
  have step := (mul_le_mul_of_nonneg_right infl Lnn).trans (mul_le_mul_of_nonneg_left Lq hI0)
  have key : ((r - I*(r*lam - (r-c) + (r-c)*(E/(c*lo)^3)) : ℚ) : ℝ)*ℓ +
      ((X - I*(37/25)*(lam + E/(c*lo)^3) : ℚ) : ℝ) =
      (r:ℝ)*ℓ + X - I*(ℓ*((r:ℝ)*lam - (r-c) + (r-c)*ε) + 1.48*((lam:ℝ) + ε)) := by
    rw [hε]
    push_cast
    ring
  rw [key]
  linarith [core, step, hfl]

/-! ### 3. Coefficients -/

/-- The rational Greaves weight of a row at exponent `x`. -/
def wq (r : BandRow) (x : ℚ) : ℚ :=
  min (r.U - r.V) (min (x - r.V) (r.curve * 9 * (r.U - 1/3) * x^2))

theorem cut_eq_exp (r : BandRow) (n : ℕ) (e : ℚ) :
    r.cut n e = Real.exp ((r.tau:ℝ) * logX n * e) := G25.cut_exponential r n e

/-- The Greaves weight of an integer `p ∈ [1, D^v)` is at most `wq v` (`v ≥ 0`). -/
theorem weight_le (r : BandRow) (n p : ℕ) (hU : 1/3 ≤ r.U) (hcurve : 0 ≤ r.curve)
    (hbase : 1 < (r.kernel n).D) (hp : 1 ≤ p) (v : ℚ) (hv : 0 ≤ v)
    (hpv : (p:ℝ) < r.cut n v) : (r.kernel n).w p ≤ (wq r v : ℝ) := by
  have hD := hbase
  set D := (r.kernel n).D
  have hlD : 0 < Real.log D := Real.log_pos hD
  set t := Real.log p / Real.log D
  have ht0 : 0 ≤ t := div_nonneg (Real.log_natCast_nonneg p) hlD.le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have htv : t ≤ v := by
    have hl := Real.log_lt_log hp0 hpv
    have : Real.log (r.cut n v) = v * Real.log D := by
      unfold BandRow.cut
      rw [Real.log_rpow (zero_lt_one.trans hD)]
    rw [this] at hl
    exact ((div_le_iff₀ hlD).mpr hl.le)
  have hq : (0:ℝ) ≤ r.curve * 9 * (r.U - 1/3) := by
    have h1 : (0:ℝ) ≤ r.curve := by exact_mod_cast hcurve
    have h2 : (0:ℝ) ≤ r.U - 1/3 := by
      have : ((1/3:ℚ):ℝ) ≤ r.U := by exact_mod_cast hU
      push_cast at this; linarith
    positivity
  have hsq : t^2 ≤ (v:ℝ)^2 := pow_le_pow_left₀ ht0 htv 2
  show min ((r.U:ℝ) - r.V) (min (t - r.V) ((r.curve:ℝ)*9*((r.U:ℝ)-1/3)*t^2)) ≤ ((wq r v : ℚ) : ℝ)
  unfold wq
  push_cast
  exact min_le_min le_rfl (min_le_min (by linarith) (mul_le_mul_of_nonneg_left hsq hq))

/-- A linear-fractional function on an interval is at most its larger endpoint value. -/
theorem frac_le_max {α β γ δ x x0 x1 : ℝ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : 0 < γ*x0 + δ) (h1 : 0 < γ*x1 + δ) :
    (α*x + β)/(γ*x + δ) ≤ max ((α*x0 + β)/(γ*x0 + δ)) ((α*x1 + β)/(γ*x1 + δ)) := by
  set M := max ((α*x0 + β)/(γ*x0 + δ)) ((α*x1 + β)/(γ*x1 + δ))
  have a0 : α*x0 + β ≤ M*(γ*x0 + δ) := (div_le_iff₀ h0).mp (le_max_left _ _)
  have a1 : α*x1 + β ≤ M*(γ*x1 + δ) := (div_le_iff₀ h1).mp (le_max_right _ _)
  have hx : 0 < γ*x + δ := by
    rcases le_total 0 γ with g | g
    · nlinarith
    · nlinarith
  rw [div_le_iff₀ hx]
  -- the affine function (α - Mγ) x + (β - Mδ) is ≤ 0 at both ends, hence in between
  rcases le_total 0 (α - M*γ) with s | s
  · nlinarith
  · nlinarith

/-- `|λ_p|` of the restricted primary square through the radius ratio `R/p`. -/
theorem coeff_abs_le (R C : ℝ) (p : ℕ) (hp : p.Prime) (hR : 1 < R) (hpR : (p:ℝ) ≤ R)
    (I : ℝ) (hI : (p:ℝ)/((p:ℝ)-1) ≤ I) (Gl : ℝ) (hGl : 0 < Gl)
    (hG : Gl ≤ gram (gramSupport R C)) (Lp : ℝ) (hLp : Real.log R - Real.log p ≤ Lp) :
    |selbergCoeff (gramSupport R C) p| ≤ I * (Lp + 1.48) / Gl := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have p1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hG0 : 0 < gram (gramSupport R C) := hGl.trans_le hG
  have key := primeCoeff_gram R C p hp hR
  have hmed := (G13.full_gram (R/p) ((one_le_div pp).mpr hpR)).2.1
  rw [Real.log_div (zero_lt_one.trans hR).ne' pp.ne'] at hmed
  have sm0 : 0 ≤ gram (gramSupport (R/p) (R/p)) := sum_nonneg fun _ _ => by positivity
  have hq0 : 0 ≤ (p:ℝ)/((p:ℝ)-1) := div_nonneg pp.le (by linarith)
  have up : |selbergCoeff (gramSupport R C) p| * gram (gramSupport R C) ≤ I * (Lp + 1.48) := by
    refine key.trans (mul_le_mul hI (hmed.trans (by linarith)) sm0 (hq0.trans hI))
  have hnum : 0 ≤ I * (Lp + 1.48) := (mul_nonneg (abs_nonneg _) hG0.le).trans up
  rw [le_div_iff₀ hGl]
  calc |selbergCoeff (gramSupport R C) p| * Gl ≤
      |selbergCoeff (gramSupport R C) p| * gram (gramSupport R C) :=
        mul_le_mul_of_nonneg_left hG (abs_nonneg _)
    _ ≤ _ := up

end
end LegendreP2.Proofs.Q7
