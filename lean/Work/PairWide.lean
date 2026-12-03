import LegendreP2.Proofs.Q7.PairShared
import LegendreP2.Proofs.K2.PhaseQuote
import LegendreP2.Proofs.K3.PhaseQuote3
import LegendreP2.Proofs.K4.SmallPhase

/-! S9 nonzero residual-prime tariff at fixed secondary radius 5000. The primary Gram and affine checks mirror K4. The primary phase uses Q5's
unrestricted-radius theorem with the exact rational coefficient. A Q7 Selberg bound on the pq quotient
replaces its original wheel price. All synthesis runs outside the source project. -/
namespace LegendreP2.Proofs.S9PairsWide
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA
open LegendreP2.Proofs.K3 LegendreP2.Proofs.K4.SmallPhase
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def gramCheck4 (w : Quote) : Bool :=
  decide ((5000 ≤ w.R ∨ costOf smallTab w.R ≠ none) ∧ 2 ≤ w.R ∧ w.R ≤ 10000000000 ∧ 0 < w.cube ∧ w.cube^3 ≤ w.R ∧
    0 < w.gram ∧ 0 ≤ w.logLo ∧ w.logLo ≤ w.logHi ∧
    (expPoint 16 w.logLo).hi ≤ (w.R:ℚ) ∧ (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo ∧
    w.gram ≤ w.logLo + GramK3.bonus3 w.R)

def pairRate (r : BandRow) : ℚ :=
  1/9 + Q7.phaseConst 0 5000/(4*r.delta*(1-r.delta)*9^2)

def pairCheck (v : ResidualQuote) (c : ℚ) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let w := v.base
  decide (5000 ≤ w.R ∧ (5000 : ℚ)^2 * v.P * w.ratio ≤ 1 ∧
    amplitude r e*(r.tau*hi)*(1/w.gram+c*((w.R:ℚ)^2*w.ratio)^2/(4*r.delta*(1-r.delta)*w.gram^2)) +
      (r.tau*hi)*v.discount r e*(pairRate r * PrimeMassA.primeRecipCap v.m v.P) ≤ e.height)

private theorem secondaryGram : (9:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (5000:ℝ) 5000) := by
  have hx := (expPoint_sound 16 (8:ℚ)).2
  have hr : ((expPoint 16 (8:ℚ)).hi:ℚ) ≤ 5000 := by decide +kernel
  have he : Real.exp 8 ≤ 5000 := by
    apply le_trans _ (by exact_mod_cast hr : ((expPoint 16 (8:ℚ)).hi:ℝ) ≤ 5000)
    simpa using hx
  have hl : (8:ℝ) ≤ Real.log 5000 := (Real.le_log_iff_exp_le (by norm_num)).mpr he
  linarith [GramFloorA.five 5000 (by norm_num)]

private theorem secondaryPrice (r : BandRow) (n q p P : ℕ) (ratio : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hp : 0 < p) (hP : p < P) (cut : (5000:ℝ) ≤ q)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (qe : (q:ℝ)/(2*n) ≤ ratio) (lim : (5000:ℝ)^2 * P * ratio ≤ 1) :
    quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q) * ((pairRate r:ℝ)/(p:ℝ) + 0) := by
  have zr : 0 ≤ ratio := (div_nonneg (by positivity) (by positivity)).trans qe
  have qb : (q:ℝ) ≤ (2*n)*ratio := by
    have h := (div_le_iff₀ (show 0 < (2:ℝ)*n by positivity)).mp qe
    linarith only [h]
  have lim' : (5000:ℝ)^2 * p * ratio ≤ 1 := by
    apply le_trans _ lim
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP.le) (by positivity)) zr
  have sz : (5000:ℝ)^2*((p*q:ℕ):ℝ) ≤ 2*n*1 := calc
    _ = ((5000:ℝ)^2*p)*q := by push_cast; ring
    _ ≤ ((5000:ℝ)^2*p)*((2*n)*ratio) := mul_le_mul_of_nonneg_left qb (by positivity)
    _ = (2*n)*((5000:ℝ)^2*p*ratio) := by ring
    _ ≤ 2*n*1 := mul_le_mul_of_nonneg_left lim' (by positivity)
  have z := Q7.residualPair_price r n q p 5000 5000 9 1 0 5000
    hn hq hp hd (by norm_num) cut (by norm_num) secondaryGram (by norm_num)
    sz (by decide) (by norm_num) (by norm_num)
  simpa [pairRate] using z

def leafCheck4 (v : ResidualQuote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && gramCheck4 v.base && v.base.radiusCheck r e &&
    v.markCheck r e && v.base.widthCheck r e && pairCheck v (Q5.PhaseUniform.phaseCostU v.base.R) r hi e

def treeCheck4 : ResidualTree → BandRow → ℚ → AbelStep → Bool
  | .leaf v, r, hi, e => leafCheck4 v r hi e
  | .split l h, r, hi, e =>
    let m := (r.lo+hi)/2
    treeCheck4 l (restrictWindow r r.lo m) m e && treeCheck4 h (restrictWindow r m hi) hi e

def treeAt4 (t : ResidualTree) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some code,some hi => treeCheck4 t (frozenRow i).band hi (rowStep i code)
  | _,_ => false

private theorem gram4 (w : Quote) (h : gramCheck4 w = true) :
    (5000 ≤ w.R ∨ costOf smallTab w.R ≠ none) ∧ w.R ≤ 10000000000 ∧ 1 < (w.R:ℝ) ∧ 0 < (w.gram:ℝ) ∧
    Real.log w.R ≤ (w.logHi:ℝ) ∧ (w.gram:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (w.R:ℝ) w.R) := by
  simp only [gramCheck4,decide_eq_true_eq] at h
  obtain ⟨rMin,r2,rMax,mPos,cube,gPos,_,_,lowExp,topExp,gMin⟩ := h
  have r1 : 1 < (w.R:ℝ) := by exact_mod_cast (show 1 < w.R by omega)
  have rp : 0 < (w.R:ℝ) := zero_lt_one.trans r1
  have lowE := (expPoint_sound 16 w.logLo).2.trans ((Rat.cast_le (K := ℝ)).mpr lowExp)
  have highE := ((Rat.cast_le (K := ℝ)).mpr topExp).trans (expPoint_sound 16 w.logHi).1
  push_cast at lowE highE
  have bl : (w.logLo:ℝ) ≤ Real.log w.R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) lowE
  have bh : Real.log w.R ≤ (w.logHi:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log rp highE
  refine ⟨rMin,rMax,r1,Rat.cast_pos.mpr gPos,bh,?_⟩
  have gm := (Rat.cast_le (K := ℝ)).mpr gMin
  rw [Rat.cast_add] at gm
  exact gm.trans ((add_le_add bl le_rfl).trans (GramK3.gramBound3 w.R (by omega)))

/-- Pay the residual on the explicit interval of small primes and prove
the coefficient vanishes on every remaining supported prime. -/
theorem leafSound (v : ResidualQuote)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : leafCheck4 v r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  let w := v.base
  let c := Q5.PhaseUniform.phaseCostU w.R
  simp only [leafCheck4,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,mark⟩,width⟩,budget⟩ := ok
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  obtain ⟨rMin,rMax,r1,gpos,logHi,gramLo⟩ := gram4 w gr
  have hcost : 0 ≤ c := Q5.PhaseUniform.phaseCostU_nonneg w.R
  simp only [Quote.radiusCheck,decide_eq_true_eq] at radius
  simp only [Quote.widthCheck,decide_eq_true_eq] at width
  simp only [ResidualQuote.markCheck,decide_eq_true_eq,mul_right_comm r.tau r.lo r.a] at mark
  obtain ⟨zPos,rhoPos,frac,etaPos,fit,_,mLo,_,pPos,pMax,logPHi0,PLo,PHi,eps0,leftZ,leftP,rightHi⟩ := mark
  simp only [pairCheck,decide_eq_true_eq] at budget
  obtain ⟨r5000,lim,payment⟩ := budget
  have expPLo := (expPoint_sound 16 v.logPLo).2.trans ((Rat.cast_le (K := ℝ)).mpr PLo)
  have expPHi := ((Rat.cast_le (K := ℝ)).mpr PHi).trans (expPoint_sound 16 _).1
  push_cast at expPLo expPHi
  have ppos : 0 < (v.P:ℝ) := by exact_mod_cast zero_lt_one.trans pPos
  have logPLo : (v.logPLo:ℝ) ≤ Real.log v.P := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) expPLo
  have logPHi : Real.log v.P ≤ (v.logPHi:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log ppos expPHi
  have ellmin : 0 < (r.tau:ℝ)*r.lo := mul_pos (Rat.cast_pos.mpr ht) (Rat.cast_pos.mpr hl)
  have epsR := (Rat.cast_nonneg (K := ℝ)).mpr eps0
  have etaR := (Rat.cast_nonneg (K := ℝ)).mpr etaPos
  have hpLog := (Rat.cast_nonneg (K := ℝ)).mpr logPHi0
  have K0 : 0 ≤ (amplitude r e:ℝ) := (Rat.cast_pos.mpr hamp).le
  have zPos' := (Rat.cast_lt (K := ℝ)).mpr zPos
  have rhoPos' := (Rat.cast_le (K := ℝ)).mpr rhoPos
  have frac' := (Rat.cast_le (K := ℝ)).mpr frac
  have mLo' := (Rat.cast_le (K := ℝ)).mpr mLo
  have fit' := (Rat.cast_le (K := ℝ)).mpr fit
  have lz := (Rat.cast_le (K := ℝ)).mpr leftZ
  have lp := (Rat.cast_le (K := ℝ)).mpr leftP
  have rh := (Rat.cast_le (K := ℝ)).mpr rightHi
  have budget' := (Rat.cast_le (K := ℝ)).mpr payment
  push_cast at zPos' rhoPos' frac' mLo' fit' lz lp rh budget'
  have curEq : ((curvature r:ℚ):ℝ) = (r.curve:ℝ)*9*((r.U:ℝ)-1/3) := by
    unfold curvature
    push_cast <;> rfl
  rw [curEq] at fit'
  have right : 0 ≤ 1-(w.rho:ℝ)*1.48/w.gram-(w.eta:ℝ)*w.logHi/((r.tau:ℝ)*r.lo) := by
    simpa only [sub_self,zero_add,show (1.48:ℝ) = 37/25 by norm_num] using rh
  have coeff : (v.discount r e:ℝ) = 2*(amplitude r e:ℝ)*w.eta*
      ((v.logPHi:ℝ)/((r.tau:ℝ)*r.lo))*v.eps := by
    unfold ResidualQuote.discount
    push_cast <;> rfl
  have d0 : 0 ≤ (v.discount r e:ℝ) := by
    rw [coeff]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) K0) etaR)
      (div_nonneg hpLog ellmin.le)) epsR
  have dpos : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by
    refine ⟨Rat.cast_pos.mpr hd,?_⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K := ℝ)).mpr hd')
  have zbox := (expPoint_sound 16 (r.tau*r.a*r.lo)).1
  push_cast at zbox
  have zExp : Real.exp ((r.tau:ℝ)*r.a*r.lo) ≤ (r.kernel n).z := by
    change _ ≤ r.cut n r.a
    rw [cut_exponential,mul_right_comm (r.tau:ℝ) (logX n) (r.a:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1
      (mul_nonneg (Rat.cast_pos.mpr ht).le (Rat.cast_nonneg.mpr ha)))
  intro q hp hlow
  have mem : InCell r n e q := ⟨hp,hlow⟩
  have prime := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp)
  obtain ⟨hz,hy⟩ := domain q mem
  have dom := MomentDomainA.verify (R := (w.R:ℚ)) (Q := w.ratio) hh hn hc mem hl ht ha
    he0 he1 hx hcur (Nat.cast_nonneg _) width.1.le radius.1 radius.2 width.2
  have exterior : 11 < q := by
    have h : (11:ℝ) < (q:ℝ) := zPos'.trans_le ((zbox.trans zExp).trans hz)
    exact_mod_cast h
  have zbase : (1:ℝ) < (((expPoint 16 (r.tau*r.a*r.lo)).lo:ℚ):ℝ) :=
    (by norm_num : (1:ℝ) < 11).trans zPos'
  have small (p : ℕ) (h : p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q)
      (cutoff : p < v.P) : v.m ≤ p ∧ pairCoeff (r.kernel n) (gramSupport (w.R:ℝ) w.R)
        (amplitude r e:ℝ) p ≤ (v.discount r e:ℝ) := by
    have hpbase := dom.prime_floor p (by simpa only [Rat.cast_natCast] using h)
    have hlo := dom.prime_log_lo p (by simpa only [Rat.cast_natCast] using h)
    have hw := dom.prime_weight p (by simpa only [Rat.cast_natCast] using h)
    have pr := (Finset.mem_filter.mp h).2.1
    have pl : Real.log p ≤ (v.logPHi:ℝ) :=
      (Real.log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr cutoff.le)).trans logPHi
    refine ⟨(Nat.cast_le (α := ℝ)).mp (mLo'.trans hpbase),?_⟩
    rw [coeff]
    apply pair_slack r1 h logHi gramLo gpos zbase hpbase rhoPos' frac' ellmin hlo etaR K0 hw
      fit' epsR pl _ right
    simpa only [show (1.48:ℝ) = 37/25 by norm_num] using lz
  have large (p : ℕ) (h : p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q)
      (cutoff : v.P ≤ p) : pairCoeff (r.kernel n) (gramSupport (w.R:ℝ) w.R)
        (amplitude r e:ℝ) p = 0 := by
    have hpbase := dom.prime_floor p (by simpa only [Rat.cast_natCast] using h)
    have hw := dom.prime_weight p (by simpa only [Rat.cast_natCast] using h)
    have pl : (v.logPLo:ℝ) ≤ Real.log p :=
      logPLo.trans (Real.log_le_log ppos (Nat.cast_le.mpr cutoff))
    apply pair_zero r1 h logHi gramLo gpos zbase hpbase rhoPos' frac' ellmin pl etaR K0 hw fit' _ right
    simpa only [show (1.48:ℝ) = 37/25 by norm_num] using lp
  have qcut : (r.kernel n).cut q ≤ (q:ℝ) := max_le hz (min_le_left _ _)
  have cut5000 : (5000:ℝ) ≤ q := by
    apply (show (5000:ℝ) ≤ w.R by exact_mod_cast r5000).trans
    exact (by simpa only [Rat.cast_natCast] using dom.cut : (w.R:ℝ) ≤ (r.kernel n).cut q).trans qcut
  have rate0 : 0 ≤ (pairRate r : ℝ) := by
    unfold pairRate
    push_cast
    have ph : 0 ≤ (Q7.phaseConst 0 5000 : ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ Q7.phaseConst 0 5000)
    have dle : 0 ≤ 1-(r.delta:ℝ) := by linarith [dpos.2]
    positivity
  have uq : ∀ p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q, p < v.P →
      quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q) * ((pairRate r:ℝ)/(p:ℝ) + 0) := by
    intro p hp hP
    have pp := (Finset.mem_filter.mp hp).2.1
    apply secondaryPrice r n q p v.P (w.ratio:ℝ) hn prime.pos pp.pos hP cut5000 dpos dom.quotient
    exact_mod_cast lim
  apply paidFixedPairsWith r e n q v.m v.P (w.R:ℝ) (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ)
    ((r.tau:ℝ)*hi) c (v.discount r e:ℝ) (PrimeMassA.primeRecipCap v.m v.P:ℚ)
    (PrimeMassA.primeCard v.m v.P:ℕ) (pairRate r:ℝ) 0
    (Rat.cast_nonneg.mpr hcost) hn prime exterior hk hz hy dpos r1
    (by simpa only [Rat.cast_natCast] using dom.cut) dom.amp K0 gpos gramLo
    dom.ell_pos dom.ell_hi dom.quotient d0 rate0 le_rfl uq small large
  · exact PrimeMassA.recip_le v.m v.P pMax
  · exact_mod_cast PrimeMassA.card_le v.m v.P pMax
  · exact Q5.PhaseUniform.phase_uniform w.R w.R ((by decide : 2 ≤ 5000).trans r5000) r n q hn prime.pos dpos
  · simpa only [mul_zero, add_zero] using budget'


theorem treeSound (t : ResidualTree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : treeCheck4 t r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf v => exact leafSound v hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [treeCheck4,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

theorem treePaid (t : ResidualTree)
    (i : Fin 38) (j : ℕ) (ok : treeAt4 t i j = true) : PaidIndex i j := by
  apply paidIndex_intro
  unfold treeAt4 at ok
  cases hx : (packedRow i).codes[j]? with
  | none => simp [hx] at ok
  | some code =>
    cases hb : (frozenRow i).band.hi with
    | none => simp [hx,hb] at ok
    | some hi =>
      refine ⟨code,rfl,?_⟩
      intro n hn hL
      have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
      have hk := (G21.band_geometry _ n hn hL tab.1 (verifiedDegree _ _ tab.2.1)).1
      apply treeSound t hb (by simpa [hx,hb] using ok) n hn hL hk
      intro q h
      exact cell_outer_domain _ _ n q code (frozen_check i) (List.mem_of_getElem? hx) hk h.1 h.2


#print axioms treePaid
end LegendreP2.Proofs.S9PairsWide
