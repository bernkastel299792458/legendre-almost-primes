import LegendreP2.Proofs.K2.PhaseQuote
import LegendreP2.Proofs.K3.PhaseQuote3
import LegendreP2.Proofs.K4.SmallPhase

/-! K4.  The K3 leaf checker (K3/PhaseQuote3.lean) with the phase first-moment tariff extended below
R = 5000: a leaf radius must be ≥ 5000 (K2 bands, PhaseTariff.strongPhase) or one of the exact small radii of
K4.SmallPhase.smallTab (tariff phaseCost4, theorem strongPhase4).  Gram floor unchanged (GramK3.bonus3,
whose checkpoint table covers the small radii).  Data structures and all other checks are K2's, unchanged;
the proofs below are K3's with the tariff lemma swapped. -/

namespace LegendreP2.Proofs.K4.PhaseSquareK4
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA
open LegendreP2.Proofs.K3 LegendreP2.Proofs.K4.SmallPhase
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def gramCheck4 (w : Quote) : Bool :=
  decide ((5000 ≤ w.R ∨ costOf smallTab w.R ≠ none) ∧ 2 ≤ w.R ∧ w.R ≤ 104060400 ∧ 0 < w.cube ∧ w.cube^3 ≤ w.R ∧
    0 < w.gram ∧ 0 ≤ w.logLo ∧ w.logLo ≤ w.logHi ∧
    (expPoint 16 w.logLo).hi ≤ (w.R:ℚ) ∧ (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo ∧
    w.gram ≤ w.logLo + GramK3.bonus3 w.R)

def leafCheck4 (v : ResidualQuote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && gramCheck4 v.base && v.base.radiusCheck r e &&
    v.markCheck r e && v.base.widthCheck r e && v.budgetCheck (phaseCost4 v.base.R) r hi e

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
    (5000 ≤ w.R ∨ costOf smallTab w.R ≠ none) ∧ w.R ≤ 104060400 ∧ 1 < (w.R:ℝ) ∧ 0 < (w.gram:ℝ) ∧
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
theorem leafSound4 (v : ResidualQuote)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : leafCheck4 v r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  let w := v.base
  let c := phaseCost4 w.R
  simp only [leafCheck4,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,mark⟩,width⟩,budget⟩ := ok
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  obtain ⟨rMin,rMax,r1,gpos,logHi,gramLo⟩ := gram4 w gr
  have hcost : 0 ≤ c := phaseCost4_nonneg w.R rMin
  simp only [Quote.radiusCheck,decide_eq_true_eq] at radius
  simp only [Quote.widthCheck,decide_eq_true_eq] at width
  simp only [ResidualQuote.markCheck,decide_eq_true_eq,mul_right_comm r.tau r.lo r.a] at mark
  obtain ⟨zPos,rhoPos,frac,etaPos,fit,_,mLo,_,pPos,pMax,logPHi0,PLo,PHi,eps0,leftZ,leftP,rightHi⟩ := mark
  simp only [ResidualQuote.budgetCheck,decide_eq_true_eq] at budget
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
  have budget' := (Rat.cast_le (K := ℝ)).mpr budget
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
  apply paidFixedPairs r e n q v.m v.P (w.R:ℝ) (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ)
    ((r.tau:ℝ)*hi) c (v.discount r e:ℝ) (PrimeMassA.primeRecipCap v.m v.P:ℚ)
    (PrimeMassA.primeCard v.m v.P:ℕ) (Rat.cast_nonneg.mpr hcost) hn prime exterior hk hz hy dpos r1
    (by simpa only [Rat.cast_natCast] using dom.cut) dom.amp K0 gpos gramLo
    dom.ell_pos dom.ell_hi dom.quotient d0 small large
  · exact PrimeMassA.recip_le v.m v.P pMax
  · exact_mod_cast PrimeMassA.card_le v.m v.P pMax
  · exact strongPhase4 w.R rMin rMax r n q hn prime.pos dpos
  · exact budget'

theorem treeSound4 (t : ResidualTree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : treeCheck4 t r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf v => exact leafSound4 v hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [treeCheck4,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

theorem treePaid4 (t : ResidualTree)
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
      apply treeSound4 t hb (by simpa [hx,hb] using ok) n hn hL hk
      intro q h
      exact cell_outer_domain _ _ n q code (frozen_check i) (List.mem_of_getElem? hx) hk h.1 h.2


#print axioms treePaid4
end LegendreP2.Proofs.K4.PhaseSquareK4
