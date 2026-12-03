import LinearEnvelope
import LegendreP2.Proofs.K2.PhaseQuote
import LegendreP2.Proofs.K3.PhaseQuote3
import LegendreP2.Proofs.K4.SmallPhase

namespace LegendreP2.Proofs.S9LinearCheck
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA
open LegendreP2.Proofs.K3 LegendreP2.Proofs.K4.SmallPhase
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def gramCheck4 (w : Quote) : Bool :=
  decide (2 ≤ w.R ∧ w.R ≤ 10000000000 ∧ 0 < w.cube ∧ w.cube^3 ≤ w.R ∧
    0 < w.gram ∧ 0 ≤ w.logLo ∧ w.logLo ≤ w.logHi ∧
    (expPoint 16 w.logLo).hi ≤ (w.R:ℚ) ∧ (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo ∧
    w.gram ≤ w.logLo + GramK3.bonus3 w.R)


def sec (v : ResidualQuote) : ℕ := ⌊v.base.eta⌋₊

def secLog : ℕ → ℚ
  | 500 => 6213/1000
  | 1179 => 7071/1000
  | 2527 => 7833/1000
  | 5417 => 8596/1000
  | 10557 => 9263/1000
  | 22630 => 10026/1000
  | 48509 => 10788/1000
  | 103983 => 11550/1000
  | _ => 0

def secG (s : ℕ) : ℚ := secLog s + GramK3.bonus3 s
def rate (v : ResidualQuote) (r : BandRow) : ℚ :=
  let s := sec v
  1/secG s + ((s:ℚ)^2*v.P*v.base.ratio)^2*Q7.phaseConst 2 s/(4*r.delta*(1-r.delta)*(secG s)^2)

def box (r : BandRow) (e : AbelStep) (w : Quote) (l h t D : ℚ) : Bool :=
  let E := r.tau*r.lo
  let K := amplitude r e
  let A := 1-w.rho*(w.logHi+37/25)/w.gram
  let B := w.rho/w.gram
  let f := fun x => x/E-r.V-K*(2*t*(A+B*x)-t^2)
  decide (0 ≤ t ∧ 0 ≤ D ∧ f l ≤ D ∧ f h ≤ D)

def mark (v : ResidualQuote) (r : BandRow) (e : AbelStep) : Bool :=
  let w := v.base
  let E := r.tau*r.lo
  let z := r.tau*r.a*r.lo
  let low := (expPoint 16 z).lo
  let A := 1-w.rho*(w.logHi+37/25)/w.gram
  let B := w.rho/w.gram
  decide (11 < low ∧ 1 ≤ w.rho ∧ low ≤ w.rho*(low-1) ∧ (v.m:ℚ) ≤ low ∧
    1 < v.P ∧ v.P ≤ 2000 ∧ (expPoint 16 v.logPLo).hi ≤ (v.P:ℚ) ∧
    (v.P:ℚ) ≤ (expPoint 16 v.logPHi).lo ∧ 0 ≤ v.eps) &&
  box r e w z v.logPHi (1/(2*amplitude r e*B*E)) v.eps &&
  box r e w v.logPLo w.logHi (A+B*v.logPLo) 0

def price (v : ResidualQuote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let w := v.base
  let s := sec v
  decide (2 ≤ s ∧ s ≤ w.R ∧ s+1 ≤ 10000^3 ∧ 0 < secG s ∧ (expPoint 16 (secLog s)).hi ≤ (s:ℚ) ∧
    amplitude r e*(r.tau*hi)*(1/w.gram+Q5.PhaseUniform.phaseCostU w.R*((w.R:ℚ)^2*w.ratio)^2/
       (4*r.delta*(1-r.delta)*w.gram^2)) + (r.tau*hi)*v.eps*(rate v r*PrimeMassA.primeRecipCap v.m v.P) ≤ e.height)

def leafCheck4 (v : ResidualQuote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && gramCheck4 v.base && v.base.radiusCheck r e &&
    mark v r e && v.base.widthCheck r e && price v r hi e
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
    w.R ≤ 10000000000 ∧ 1 < (w.R:ℝ) ∧ 0 < (w.gram:ℝ) ∧
    Real.log w.R ≤ (w.logHi:ℝ) ∧ (w.gram:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (w.R:ℝ) w.R) := by
  simp only [gramCheck4,decide_eq_true_eq] at h
  obtain ⟨r2,rMax,mPos,cube,gPos,_,_,lowExp,topExp,gMin⟩ := h
  have r1 : 1 < (w.R:ℝ) := by exact_mod_cast (show 1 < w.R by omega)
  have rp : 0 < (w.R:ℝ) := zero_lt_one.trans r1
  have lowE := (expPoint_sound 16 w.logLo).2.trans ((Rat.cast_le (K := ℝ)).mpr lowExp)
  have highE := ((Rat.cast_le (K := ℝ)).mpr topExp).trans (expPoint_sound 16 w.logHi).1
  push_cast at lowE highE
  have bl : (w.logLo:ℝ) ≤ Real.log w.R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) lowE
  have bh : Real.log w.R ≤ (w.logHi:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log rp highE
  refine ⟨rMax,r1,Rat.cast_pos.mpr gPos,bh,?_⟩
  have gm := (Rat.cast_le (K := ℝ)).mpr gMin
  rw [Rat.cast_add] at gm
  exact gm.trans ((add_le_add bl le_rfl).trans (GramK3.gramBound3 w.R (by omega)))


private theorem boxSound {r : BandRow} {e : AbelStep} {w : Quote} {l h t D : ℚ} {x weight lam : ℝ}
    (ok : box r e w l h t D = true) (xl : (l:ℝ) ≤ x) (xh : x ≤ (h:ℝ))
    (kw : weight ≤ x/((r.tau:ℝ)*r.lo)-r.V) (kc : 0 ≤ (amplitude r e:ℝ))
    (lower : (1-(w.rho:ℝ)*(w.logHi+1.48)/w.gram)+(w.rho/w.gram:ℝ)*x ≤ 1+lam) :
    max 0 (weight-(amplitude r e:ℝ)*(1+lam)^2) ≤ (D:ℝ) := by
  simp only [box,decide_eq_true_eq] at ok
  obtain ⟨t0,d0,aa,bb⟩ := ok
  have a := (Rat.cast_le (K := ℝ)).mpr aa
  have b := (Rat.cast_le (K := ℝ)).mpr bb
  push_cast at a b
  apply S9Linear.tangent xl xh kw kc (Rat.cast_nonneg.mpr t0) (Rat.cast_nonneg.mpr d0) lower
  · simpa only [show (1.48:ℝ) = 37/25 by norm_num] using a
  · simpa only [show (1.48:ℝ) = 37/25 by norm_num] using b

private theorem secPrice {v : ResidualQuote} {r : BandRow} {n q p : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hp : 0 < p) (hP : p < v.P)
    (s2 : 2 ≤ sec v) (sc : (sec v:ℝ) ≤ q) (sK : sec v+1 ≤ 10000^3)
    (gp : 0 < secG (sec v)) (ex : (expPoint 16 (secLog (sec v))).hi ≤ (sec v:ℚ))
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (qe : (q:ℝ)/(2*n) ≤ (v.base.ratio:ℝ)) :
    quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q)*((rate v r:ℝ)/(p:ℝ)+0) := by
  let s := sec v
  have sx : 1 < (s:ℝ) := by exact_mod_cast s2
  have hlog : (secLog s:ℝ) ≤ Real.log s := by
    have eb := (expPoint_sound 16 (secLog s)).2.trans ((Rat.cast_le (K := ℝ)).mpr ex)
    push_cast at eb
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) eb
  have gram : (secG s:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (s:ℝ) s) := by
    have lb := GramK3.gramBound3 s (by dsimp [s]; omega)
    have ab := add_le_add_left hlog (GramK3.bonus3 s:ℝ)
    simpa [secG] using ab.trans lb
  have zr : 0 ≤ (v.base.ratio:ℝ) := (div_nonneg (by positivity) (by positivity)).trans qe
  have qb := (div_le_iff₀ (show 0 < (2:ℝ)*n by positivity)).mp qe
  have sz : (s:ℝ)^2 * ((p*q:ℕ):ℝ) ≤ 2*n*((s:ℝ)^2*v.P*v.base.ratio) := by
    push_cast
    calc
      _ = ((s:ℝ)^2*p)*q := by ring
      _ ≤ ((s:ℝ)^2*(v.P:ℝ))*((v.base.ratio:ℝ)*(2*n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP.le) (by positivity)) qb (by positivity) (by positivity)
      _ = _ := by ring
  have z := Q7.residualPair_price r n q p s s (secG s:ℝ) ((s:ℝ)^2*v.P*v.base.ratio) 2 s
    hn hq hp hd sx sc (Rat.cast_pos.mpr gp) gram (by positivity) sz
    (by dsimp [s]; omega) le_rfl (by exact_mod_cast sK)
  simpa [rate,s] using z
theorem leafSound (v : ResidualQuote)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : leafCheck4 v r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  let w := v.base
  let c := Q5.PhaseUniform.phaseCostU w.R
  simp only [leafCheck4,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,markOk⟩,width⟩,budget⟩ := ok
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  obtain ⟨rMax,r1,gpos,logHi,gramLo⟩ := gram4 w gr
  have hcost : 0 ≤ c := Q5.PhaseUniform.phaseCostU_nonneg w.R
  simp only [Quote.radiusCheck,decide_eq_true_eq] at radius
  simp only [Quote.widthCheck,decide_eq_true_eq] at width

  simp only [mark,Bool.and_eq_true,decide_eq_true_eq] at markOk
  obtain ⟨⟨⟨zPos,rh,frac,mLo,pPos,pMax,PLo,PHi,eps0⟩,boxS⟩,boxL⟩ := markOk
  simp only [price,decide_eq_true_eq] at budget
  obtain ⟨s2,sle,sK,gp,ex,pay⟩ := budget
  have expPLo := (expPoint_sound 16 v.logPLo).2.trans ((Rat.cast_le (K := ℝ)).mpr PLo)
  have expPHi := ((Rat.cast_le (K := ℝ)).mpr PHi).trans (expPoint_sound 16 _).1
  push_cast at expPLo expPHi
  have ppos : 0 < (v.P:ℝ) := by exact_mod_cast zero_lt_one.trans pPos
  have logPLo : (v.logPLo:ℝ) ≤ Real.log v.P := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) expPLo
  have logPHi : Real.log v.P ≤ (v.logPHi:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log ppos expPHi
  have ellmin : 0 < (r.tau:ℝ)*r.lo := mul_pos (Rat.cast_pos.mpr ht) (Rat.cast_pos.mpr hl)

  have K0 : 0 ≤ (amplitude r e:ℝ) := (Rat.cast_pos.mpr hamp).le
  have zPos' := (Rat.cast_lt (K := ℝ)).mpr zPos
  have mLo' := (Rat.cast_le (K := ℝ)).mpr mLo
  have rh' := (Rat.cast_le (K := ℝ)).mpr rh
  have frac' := (Rat.cast_le (K := ℝ)).mpr frac
  have budget' := (Rat.cast_le (K := ℝ)).mpr pay
  push_cast at zPos' mLo' rh' frac' budget'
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

  have bounds (p : ℕ) (h : p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q) := by
    have pf := dom.prime_floor p (by simpa only [Rat.cast_natCast] using h)
    exact S9Linear.facts h ellmin dom.ell_lo rfl r1 gpos gramLo logHi zbase pf rh' frac'
  have small (p : ℕ) (h : p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q) (hp : p < v.P) :
      v.m ≤ p ∧ pairCoeff (r.kernel n) (gramSupport (w.R:ℝ) w.R) (amplitude r e:ℝ) p ≤ (v.eps:ℝ) := by
    have pf := dom.prime_floor p (by simpa only [Rat.cast_natCast] using h)
    have lb := dom.prime_log_lo p (by simpa only [Rat.cast_natCast] using h)
    obtain ⟨weight,cf⟩ := bounds p h
    refine ⟨(Nat.cast_le (α := ℝ)).mp (mLo'.trans pf),?_⟩
    exact boxSound boxS (by push_cast; exact lb)
      ((Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp h).2.1.pos) (Nat.cast_le.mpr hp.le)).trans logPHi) weight K0 cf
  have large (p : ℕ) (h : p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q) (hp : v.P ≤ p) :
      pairCoeff (r.kernel n) (gramSupport (w.R:ℝ) w.R) (amplitude r e:ℝ) p = 0 := by
    have ub := dom.prime_log_hi p (by simpa only [Rat.cast_natCast] using h)
    obtain ⟨weight,cf⟩ := bounds p h
    apply le_antisymm _ (le_max_left _ _)
    simpa only [Rat.cast_zero] using boxSound boxL (logPLo.trans (Real.log_le_log ppos (Nat.cast_le.mpr hp)))
      ((by simpa only [Rat.cast_natCast] using ub : Real.log p ≤ Real.log w.R).trans logHi) weight K0 cf
  have qcut : (r.kernel n).cut q ≤ (q:ℝ) := max_le hz (min_le_left _ _)
  have sc : (sec v:ℝ) ≤ q := (Nat.cast_le.mpr sle).trans
    ((by simpa only [Rat.cast_natCast] using dom.cut : (w.R:ℝ) ≤ (r.kernel n).cut q).trans qcut)
  have unit (p : ℕ) (h : p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q) (hp : p < v.P) :=
    secPrice hn prime.pos (Finset.mem_filter.mp h).2.1.pos hp s2 sc sK gp ex dpos dom.quotient
  have rate0 : 0 ≤ (rate v r:ℝ) := by
    have ph : 0 ≤ (Q7.phaseConst 2 (sec v):ℚ) := by
      unfold Q7.phaseConst Q5.PhaseUniform.rho Q5.PhaseUniform.c0 Q5.PhaseUniform.c1 Q5.PhaseUniform.c2
      positivity
    have ph' := (Rat.cast_nonneg (K := ℝ)).mpr ph
    have gp' := (Rat.cast_pos (K := ℝ)).mpr gp
    have dr : 0 < 1-(r.delta:ℝ) := by linarith [dpos.2]
    have dd := dpos.1
    unfold rate
    push_cast
    positivity
  apply paidFixedPairsWith r e n q v.m v.P (w.R:ℝ) (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ)
    ((r.tau:ℝ)*hi) c (v.eps:ℝ) (PrimeMassA.primeRecipCap v.m v.P:ℚ) (PrimeMassA.primeCard v.m v.P:ℕ)
    (rate v r:ℝ) 0 (Rat.cast_nonneg.mpr hcost) hn prime exterior hk hz hy dpos r1
    (by simpa only [Rat.cast_natCast] using dom.cut) dom.amp K0 gpos gramLo dom.ell_pos dom.ell_hi dom.quotient
    (Rat.cast_nonneg.mpr eps0) rate0 le_rfl unit small large
  · exact PrimeMassA.recip_le v.m v.P pMax
  · exact_mod_cast PrimeMassA.card_le v.m v.P pMax
  · exact Q5.PhaseUniform.phase_uniform w.R w.R (s2.trans sle) r n q hn prime.pos dpos
  · simpa only [mul_zero,add_zero] using budget'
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
end LegendreP2.Proofs.S9LinearCheck
