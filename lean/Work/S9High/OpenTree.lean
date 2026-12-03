import S9High.WideTree
import S9High.GlobalAbel
import S9High.OpenRates
namespace LegendreP2.Proofs.S9OpenTree
open LegendreP2.Proofs.S9Weighted LegendreP2.Proofs.S9Wide
open private boxSound from LinearTree
open S9OpenRates (depth secondaryGram phaseRate phaseRate_nonneg unitRate binCost restrictedFacts)
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval Finset
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K3
open LegendreP2.Proofs.S9LinearCheck (sec secG secLog)
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem phaseEstimate (r : BandRow) (n q : ℕ) (R C g c : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (hg : 0 < g) (hG : g ≤ gram (gramSupport R C)) (hc : 0 ≤ c)
    (mom : (gram (gramSupport R C))^2 * squarePhase r n q (gramSupport R C) ≤
      ((q:ℝ)/(4*r.delta*(2*n)))*(c*R^4)) :
    squarePhase r n q (gramSupport R C) ≤ ((q:ℝ)/(4*r.delta*(2*n)))*(c*R^4/g^2) := by
  have hδ := hd.1
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hG0 : 0 < gram (gramSupport R C) := hg.trans_le hG
  have X0 : 0 ≤ ((q:ℝ)/(4*r.delta*(2*n)))*(c*R^4) := by positivity
  have h1 : squarePhase r n q (gramSupport R C) ≤
      ((q:ℝ)/(4*r.delta*(2*n)))*(c*R^4) / (gram (gramSupport R C))^2 := by
    rw [le_div_iff₀ (pow_pos hG0 2), mul_comm]
    exact mom
  refine h1.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left X0 (pow_pos hg 2) (pow_le_pow_left₀ hg.le hG 2)


private theorem outer_of_sum (r : BandRow) (e : AbelStep) (n q : ℕ) (R C K g Q ellHi c F : ℝ)
    (hc : 0 ≤ c) (hn : 0 < n) (hp : q.Prime) (hk : (r.kernel n).Valid)
    (hz : (r.kernel n).z ≤ q) (hy : (q:ℝ) < (r.kernel n).y)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R) (hC : 0 < C) (hcut : C ≤ (r.kernel n).cut q)
    (hamp : (r.kernel n).W-(r.kernel n).w q ≤ K) (hK : 0 ≤ K)
    (hg : 0 < g) (hG : g ≤ gram (gramSupport R C))
    (he : 0 < (r.tau:ℝ)*logX n) (heHi : (r.tau:ℝ)*logX n ≤ ellHi)
    (hsize : (q:ℝ)/(2*n) ≤ Q) (f0 : 0 ≤ F)
    (small : quotientMass r n q (residualPairs (r.kernel n) q R C K) ≤ ((1-(r.delta:ℝ))*(2*n)/q)*F)
    (mom : (gram (gramSupport R C))^2 * squarePhase r n q (gramSupport R C) ≤
      ((q:ℝ)/(4*r.delta*(2*n)))*(c*R^4))
    (pay : K*ellHi*(1/g+c*(R^2*Q)^2/(4*(r.delta:ℝ)*(1-r.delta)*g^2)) + ellHi*F ≤ (e.height:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*e.height/q := by
  let core := K*ellHi*(1/g+c*(R^2*Q)^2/(4*(r.delta:ℝ)*(1-r.delta)*g^2))
  let ell := (r.tau:ℝ)*logX n
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < 1-(r.delta:ℝ) := by linarith [hd.2]
  have hm : 0 ≤ r.unitMass n := div_nonneg (mul_nonneg hd'.le (by positivity)) he.le
  have hex : (r.unitMass n/q)*ell = X := by
    let a : ℝ := (1-(r.delta:ℝ))*(2*n)
    change (a/ell/q)*ell = a/q
    have he0 : ell ≠ 0 := he.ne'
    field_simp [he0,hq'.ne']
  have big := charge_le_square_and_pairs squareAPI r n q hk ⟨hp,hz,hy⟩ R C K hR
    ⟨hC,hcut⟩ hamp
  rw [squarePart_price squareAPI r n q hn hp.pos ⟨hd.1.le,hd.2⟩ R C K hR] at big
  have square := scalar_price hn' hq' ⟨hd.1,hd.2.trans_lt (by norm_num)⟩ he heHi hg hG hK hc hsize
    (phaseEstimate r n q R C g c hn hp.pos hd hg hG hc mom) (show core ≤ core from le_rfl)
  change _ ≤ X*F at small
  have sc : X*F ≤ (r.unitMass n/q)*(ellHi*F) := by
    rw [← hex,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heHi f0) (div_nonneg hm hq'.le)
  have c0 : _ ≤ r.unitMass n*core/q := square
  have budget : core+ellHi*F ≤ (e.height:ℝ) := by
    dsimp [core]; linarith only [pay]
  calc
    _ ≤ _ := big
    _ ≤ r.unitMass n*core/q+(r.unitMass n/q)*(ellHi*F) := add_le_add c0 (small.trans sc)
    _ = (r.unitMass n/q)*(core+ellHi*F) := by ring
    _ ≤ (r.unitMass n/q)*e.height := mul_le_mul_of_nonneg_left budget (div_nonneg hm hq'.le)
    _ = _ := by ring


private theorem restrictedDensity {C : ℕ} {r : BandRow} {e : AbelStep} {v : ResidualQuote} {b : Band} {p n q : ℕ}
    (ok : b.check = true) (pp : p ∈ pairSupport (r.kernel n) (gramSupport (v.base.R:ℝ) C) q)
    (lb : b.a ≤ p) (ub : p < b.b)
    (ell : 0 < (r.tau:ℝ)*r.lo) (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0 ≤ (amplitude r e:ℝ)) (cur : 0 ≤ (curvature r:ℝ))
    (r1 : 1 < (v.base.R:ℝ)) (gpos : 0 < (v.base.gram:ℝ))
    (gBound : (v.base.gram:ℝ) ≤ gram (gramSupport (v.base.R:ℝ) C))
    (logHi : Real.log v.base.R ≤ (v.base.logHi:ℝ))
    (wp : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) C) (amplitude r e:ℝ) p ≤
      (density v r e b:ℝ) := by
  obtain ⟨a,_,lo,hi,_⟩ := b.facts ok
  have apos : (1:ℝ) < b.a := by exact_mod_cast a
  have ab : (b.a:ℝ) ≤ p := Nat.cast_le.mpr lb
  have pr := (Finset.mem_filter.mp pp).2.1
  have pb : p ≤ b.b-1 := by omega
  have logub := (Real.log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr pb)).trans hi
  have loglb := lo.trans (Real.log_le_log (by positivity : 0 < (b.a:ℝ)) ab)
  have denom : (0:ℝ) < (b.a:ℝ)-1 := sub_pos.mpr apos
  have rho : 1 ≤ (b.a:ℝ)/(b.a-1) := by apply (le_div_iff₀ denom).mpr; linarith
  have fr : (b.a:ℝ) ≤ (b.a:ℝ)/(b.a-1)*(b.a-1) := by rw [div_mul_cancel₀ _ denom.ne']
  have lin : (r.kernel n).w p ≤ Real.log p/((r.tau:ℝ)*r.lo)-r.V := by
    have hh := div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ell ell'
    change min _ (min (Real.log p/Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _) _) ≤ _
    rw [Real.log_exp]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right hh _)
  have small : (p:ℝ) < v.base.R := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (show p ∈ gramSupport (v.base.R:ℝ) C from (Finset.mem_filter.mp pp).1)).1)
  have ratio : (p:ℝ)/((p:ℝ)-1) ≤ (b.a:ℝ)/(b.a-1) := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [fr, mul_nonneg (sub_nonneg.mpr rho) (sub_nonneg.mpr ab)]
  have cof := Q7.one_add_coeff_ge (v.base.R:ℝ) C p pr r1 small.le _ ratio _ gpos gBound
    ((v.base.logHi:ℝ)-b.low) (sub_le_sub logHi loglb)
  let u := (b.high:ℝ)/((r.tau:ℝ)*r.lo)
  have xu : Real.log p/((r.tau:ℝ)*r.lo) ≤ u := div_le_div_of_nonneg_right logub ell.le
  have wx : (r.kernel n).w p ≤ min ((r.U:ℝ)-r.V) (min (u-r.V) ((curvature r:ℝ)*u^2)) :=
    le_min (min_le_left _ _) (le_min (lin.trans (sub_le_sub_right xu _))
      (wp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) ell.le) xu 2) cur)))
  have H := Q7.unpaid_le wx K cof
  unfold density
  push_cast
  simpa only [pairCoeff,u,show (1.48:ℝ) = 37/25 by norm_num] using H

def binFee (v : ResidualQuote) (r : BandRow) (e : AbelStep) (b : Band) : ℚ :=
  if v.P ≤ b.a ∨ (b.b:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo then 0 else binCost v r e b

def tariff (v : ResidualQuote) (r : BandRow) (e : AbelStep) : ℚ :=
  ((cells v.m).map fun b => (b.count:ℚ)*binFee v r e b).sum

def floorLog : ℚ := 131697/10000
private theorem floorLog_le : (floorLog:ℝ) ≤ Real.log 524288 := by
  norm_num [floorLog]
  apply le_of_lt
  interval_cert 64 22

def mark (v : ResidualQuote) (r : BandRow) (e : AbelStep) : Bool :=
  let w := v.base
  let A := 1-w.rho*(w.logHi+37/25)/w.gram
  let B := w.rho/w.gram
  let y := (expPoint 16 (r.tau*r.a*r.lo)).lo
  decide ((v.m:ℚ) ≤ y ∧ v.m ∈ starts ∧ 1 < v.P ∧ v.m ≤ v.P ∧ v.P ≤ v.base.R ∧ w.rho=524288/524287 ∧
    7 ≤ v.logPLo ∧ v.logPLo ≤ v.base.logHi ∧ (expPoint 16 v.logPLo).hi ≤ (v.P:ℚ) ∧
    (v.P:ℚ) ≤ (expPoint 16 v.logPHi).lo ∧
    v.base.gram ≤ v.base.logLo+GramK3.bonus3 v.base.R-S9AbelGram.loss v.P v.logPLo v.base.logHi) &&
    (decide (v.P ≤ 524288) || S9LinearCheck.box r e w floorLog v.logPHi (A+B*floorLog) 0)

def price (v : ResidualQuote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let w:=v.base
  decide (2 ≤ sec v ∧ sec v ≤ v.P ∧ sec v+1 ≤ 10000^(depth v+1) ∧ 0 < secondaryGram v ∧
    (expPoint 16 (v.eps)).hi ≤ (sec v:ℚ) ∧
    amplitude r e*(r.tau*hi)*(1/w.gram+Q5.PhaseUniform.phaseCostU w.R*((w.R:ℚ)^2*w.ratio)^2/
      (4*r.delta*(1-r.delta)*w.gram^2))+(r.tau*hi)*tariff v r e ≤ e.height)

/-- Pointwise rational logarithm enclosures valid at every natural divisor radius. -/
def primary (w : Quote) : Bool := decide (2 ≤ w.R ∧ 0 < w.gram ∧
    (expPoint 16 w.logLo).hi ≤ (w.R:ℚ) ∧ (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo)

def check (v : ResidualQuote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && primary v.base && ({v.base with R := v.P} : Quote).radiusCheck r e &&
    mark v r e && v.base.widthCheck r e && price v r hi e
def treeCheck4 : ResidualTree → BandRow → ℚ → AbelStep → Bool
  | .leaf v, r, hi, e => check v r hi e
  | .split l h, r, hi, e =>
    let m := (r.lo+hi)/2
    treeCheck4 l (restrictWindow r r.lo m) m e && treeCheck4 h (restrictWindow r m hi) hi e

def treeAt4 (t : ResidualTree) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some code,some hi => treeCheck4 t (frozenRow i).band hi (rowStep i code)
  | _,_ => false

theorem leafSound (pe : LegendreInputs.PrimeEstimates) (v : ResidualQuote)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : check v r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  let w := v.base
  let c := Q5.PhaseUniform.phaseCostU w.R
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,markOk⟩,width⟩,budget⟩ := ok
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  obtain ⟨r2,gp0,loE,hiE⟩ := of_decide_eq_true gr
  have r1 : 1 < (w.R:ℝ) := by exact_mod_cast r2
  have gpos : 0 < (w.gram:ℝ) := Rat.cast_pos.mpr gp0
  have upperExp := ((Rat.cast_le (K:=ℝ)).mpr hiE).trans (expPoint_sound 16 w.logHi).1
  have logHi : Real.log (w.R:ℝ) ≤ (w.logHi:ℝ) := (Real.log_le_iff_le_exp (zero_lt_one.trans r1)).mpr (by exact_mod_cast upperExp)
  have hcost : 0 ≤ c := Q5.PhaseUniform.phaseCostU_nonneg w.R
  simp only [Quote.radiusCheck,decide_eq_true_eq] at radius
  simp only [Quote.widthCheck,decide_eq_true_eq] at width


  simp only [mark,Bool.and_eq_true,Bool.or_eq_true] at markOk
  obtain ⟨markOk,tailOK⟩ := markOk
  obtain ⟨mLo,startsOk,cp,mc,cr,rho,amin,ab,al,cUpper,restrictedOk⟩ := of_decide_eq_true markOk
  simp only [price,decide_eq_true_eq] at budget
  obtain ⟨s2,sle,sK,gp,ex,pay⟩ := budget
  have gramLo : (w.gram:ℝ) ≤ gram (gramSupport (w.R:ℝ) v.P) := by
    have a := (expPoint_sound 16 w.logLo).2.trans ((Rat.cast_le (K := ℝ)).mpr loE)
    push_cast at a
    have lx : (w.logLo:ℝ) ≤ Real.log w.R := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) a
    apply (Rat.cast_le (K:=ℝ) |>.mpr restrictedOk).trans
    apply S9AbelGram.globalCertified pe w.R v.P v.logPLo w.logHi _ cp cr amin ab al logHi
    rw [Rat.cast_add]
    exact (add_le_add lx le_rfl).trans (GramK3.gramBound3 w.R (cp.le.trans cr))
  have ellmin : 0 < (r.tau:ℝ)*r.lo := mul_pos (Rat.cast_pos.mpr ht) (Rat.cast_pos.mpr hl)
  have K0 : 0 ≤ (amplitude r e:ℝ) := (Rat.cast_pos.mpr hamp).le
  have mLo' := (Rat.cast_le (K := ℝ)).mpr mLo
  have budget' := (Rat.cast_le (K := ℝ)).mpr pay
  push_cast at mLo' budget'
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
  have dom := MomentDomainA.verify (R := (v.P:ℚ)) (Q := w.ratio) hh hn hc mem hl ht ha
    he0 he1 hx hcur (Nat.cast_nonneg _) width.1.le radius.1 radius.2 width.2

  have qcut : (r.kernel n).cut q ≤ (q:ℝ) := max_le hz (min_le_left _ _)
  have sc : (sec v:ℝ) ≤ q := (Nat.cast_le.mpr sle).trans
    ((by simpa only [Rat.cast_natCast] using dom.cut : (v.P:ℝ) ≤ (r.kernel n).cut q).trans qcut)
  let A := pairSupport (r.kernel n) (gramSupport (w.R:ℝ) v.P) q
  let coeff := fun p => pairCoeff (r.kernel n) (gramSupport (w.R:ℝ) v.P) (amplitude r e:ℝ) p
  let mass := fun p => quotientMass r n (p*q) (fun u => siftIndicator u q)
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have dd : 0 < 1-(r.delta:ℝ) := by linarith [dpos.2]
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have pp (p : ℕ) (h : p ∈ A) : p.Prime := (Finset.mem_filter.mp h).2.1
  have bounded (p : ℕ) (hp : p ∈ A) : p < v.P := by
    have pr := pp p hp
    have inGram := (Finset.mem_filter.mp hp).1
    have cond := (Finset.mem_filter.mp inGram).2
    exact Nat.cast_lt.mp (cond.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,dvd_rfl,pr.ne_zero⟩))
  have atCut (p : ℕ) (h : p ∈ A) : p ∈ pairSupport (r.kernel n) (gramSupport (v.P:ℝ) v.P) q := by
    have hp := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr
      (Nat.cast_lt.mpr (bounded p h))), (Finset.mem_filter.mp hp.1).2⟩,hp.2⟩
  have low (p : ℕ) (h : p ∈ A) : v.m ≤ p := by
    exact (Nat.cast_le (α := ℝ)).mp (mLo'.trans (dom.prime_floor p (by simpa only [Rat.cast_natCast] using atCut p h)))
  have tail (p : ℕ) (hp : p ∈ A) (stop : 524288 ≤ p) : coeff p*mass p=0 := by
    rcases tailOK with small | boxed
    · have small' : v.P ≤ 524288 := of_decide_eq_true small
      exact False.elim ((not_lt_of_ge (small'.trans stop)) (bounded p hp))
    · have rho' : (w.rho:ℝ)=524288/524287 := by
        have eq := congrArg (fun t : ℚ => (t:ℝ)) rho
        simpa only [Rat.cast_div,Rat.cast_ofNat] using eq
      have pr : (524288:ℝ) ≤ p := by exact_mod_cast stop
      obtain ⟨weight,cf⟩ := restrictedFacts hp ellmin dom.ell_lo rfl r1 gpos gramLo logHi
        (by norm_num : (1:ℝ)<524288) pr (by rw [rho']; norm_num : 1≤(w.rho:ℝ))
        (by rw [rho'];norm_num : (524288:ℝ)≤w.rho*(524288-1))
      have top := ((Rat.cast_le (K:=ℝ)).mpr cUpper).trans (expPoint_sound 16 v.logPHi).1
      have lc : Real.log (p:ℝ) ≤ (v.logPHi:ℝ) := by
        apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (pp p hp).pos)).mpr
        exact (Nat.cast_le.mpr (bounded p hp).le).trans (by exact_mod_cast top)
      have bound := boxSound boxed (floorLog_le.trans (Real.log_le_log (by norm_num) pr)) lc weight K0 cf
      have zero : coeff p=0 := le_antisymm (by simpa only [coeff,pairCoeff,Rat.cast_zero] using bound) (le_max_left _ _)
      rw [zero,zero_mul]
  obtain ⟨chainOk,binOk⟩ := wideMesh _ startsOk
  have baseRates (b : Band) (hb : b ∈ cells v.m) : 0 ≤ (binCost v r e b:ℝ) ∧ ∀ p ∈ A, b.a≤p → p<b.b → coeff p*mass p ≤ X*(binCost v r e b:ℝ) := by
    have ok := binOk b hb
    have ds : 0 ≤ (density v r e b:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
    have un : 0 ≤ (unitRate v r b:ℝ) := by
      have sg := (Rat.cast_pos (K := ℝ)).mpr gp
      have hphi := phaseRate_nonneg (v := v) dpos
      unfold unitRate
      push_cast only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_mul]
      positivity
    have round := (Rat.cast_le (K := ℝ)).mpr (roundup_ge (density v r e b*unitRate v r b))
    rw [Rat.cast_mul] at round
    refine ⟨(mul_nonneg ds un).trans round,?_⟩
    intro p hp a bnd
    have shape := dom.prime_weight p (by simpa only [Rat.cast_natCast] using atCut p hp)
    have weak : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2 := by
      simpa [curvature] using shape
    have d := restrictedDensity ok hp a bnd ellmin dom.ell_lo K0 (Rat.cast_nonneg.mpr hcur) r1 gpos gramLo logHi weak
    have u := S9OpenRates.unit_bound ok a bnd s2 hn prime.pos sc sK gp ex dpos dom.quotient
    calc
      _ ≤ coeff p*(X*(unitRate v r b:ℝ)) := mul_le_mul_of_nonneg_left u (le_max_left _ _)
      _ ≤ (density v r e b:ℝ)*(X*(unitRate v r b:ℝ)) := mul_le_mul_of_nonneg_right d (mul_nonneg xp un)
      _ = X*((density v r e b:ℝ)*(unitRate v r b:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left round xp
  have rates (b : Band) (hb : b ∈ cells v.m) :
      0 ≤ (binFee v r e b:ℝ) ∧ ∀ p ∈ A, b.a ≤ p → p < b.b →
        coeff p*mass p ≤ X*(binFee v r e b:ℝ) := by
    by_cases skip : v.P ≤ b.a ∨ (b.b:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo
    · have eq : binFee v r e b = 0 := ite_eq_left skip
      refine ⟨by rw [eq]; norm_num,fun p hp ha hb => ?_⟩
      rcases skip with after | before
      · exact False.elim ((not_lt_of_ge (after.trans ha)) (bounded p hp))
      · have lowB := ((Rat.cast_le (K:=ℝ)).mpr before).trans (zbox.trans (zExp.trans (Finset.mem_filter.mp hp).2.2.1))
        have stop : b.b ≤ p := by exact_mod_cast lowB
        omega
    · simpa only [binFee,ite_eq_right skip] using baseRates b hb
  have listEq : (tariff v r e:ℝ) = ((cells v.m).map fun b => (b.count:ℝ)*(binFee v r e b:ℝ)).sum := by
    unfold tariff
    push_cast
    simp [Function.comp_def]
  have cap := sum_bands (cells v.m) 524288 v.m chainOk binOk A (fun p => coeff p*mass p) (fun b => (binFee v r e b:ℝ))
    X xp pp low tail rates
  have f0 : 0 ≤ (tariff v r e:ℝ) := by
    rw [listEq]
    apply List.sum_nonneg
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (Nat.cast_nonneg _) (rates b hb).1
  apply outer_of_sum r e n q (w.R:ℝ) v.P (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ) ((r.tau:ℝ)*hi) c (tariff v r e:ℝ)
    (Rat.cast_nonneg.mpr hcost) hn prime hk hz hy dpos r1 (Nat.cast_pos.mpr (by omega)) (by simpa only [Rat.cast_natCast] using dom.cut) dom.amp K0 gpos gramLo
    dom.ell_pos dom.ell_hi dom.quotient f0
  · rw [residualPairs_price r n q prime.pos hk hy (w.R:ℝ) v.P (amplitude r e:ℝ) dom.amp,listEq]
    exact cap
  · exact Q5.PhaseUniform.phase_uniform w.R v.P (s2.trans (sle.trans cr)) r n q hn prime.pos dpos
  · exact budget'
theorem treeSound (pe : LegendreInputs.PrimeEstimates) (t : ResidualTree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : treeCheck4 t r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf v => exact leafSound pe v hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [treeCheck4,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

theorem treePaid (pe : LegendreInputs.PrimeEstimates) (t : ResidualTree)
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
      apply treeSound pe t hb (by simpa [hx,hb] using ok) n hn hL hk
      intro q h
      exact cell_outer_domain _ _ n q code (frozen_check i) (List.mem_of_getElem? hx) hk h.1 h.2


#print axioms treePaid
end LegendreP2.Proofs.S9OpenTree
