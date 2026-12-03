import CofactorWindow
import CofactorCorrelated
import CofactorMixedDensity
import EarlyHarmonic
import MixedCore
-- CorrelatedBins

namespace LegendreP2.Proofs.S8CorrelatedBins
open LegendreP2.Skeleton G25 H25 K2 K2.PhaseSquareA S9Harmonic Finset LegendreP2.Interval
open S8MixedCell (Cert)
open S8CofactorBin (density density_sound Rule)
structure BandRule where
  main : Rule
  aux : Rule
  corr : Option ClosedCusp.CofactorAffine.Price
abbrev Rules := FlexSlab → BandRule

def charge (d : BandRule) (v : Cert) (r : BandRow) (e : AbelStep) (s : FlexSlab) : ℚ :=
  match d.corr with
  | some z => z.ceiling
  | none => density d.main d.aux v r e s
def priced (d : BandRule) (v : Cert) (r : BandRow) (e : AbelStep) (s : FlexSlab) : Bool :=
  match d.corr with
  | some z => z.check (d.main,d.aux) v r e s
  | none => true
open S9Weighted (roundup roundup_ge)
set_option maxHeartbeats 0

def binRate (r : BandRow) (v : Cert) (s : FlexSlab) : ℚ :=
  unitRate r s.sieve.radius s.highN s.sieve.floor v.ratio

def binCheck (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab) : Bool :=
  (rules s).main.check v.big s && (rules s).aux.check v.small s && s.sieve.check (secondaryLimit r e) && decide (1 < s.lowN ∧ s.lowN < s.highN ∧
    (9/2 ≤ s.lowLog ∧ (7 ≤ s.lowLog ∨ s.highLog ≤ 11)) ∧ s.lowLog ≤ s.highLog ∧ (expPoint 16 s.lowLog).hi ≤ (s.lowN:ℚ) ∧
    (s.highN:ℚ)≤(expPoint 16 s.highLog).lo ∧
    s.sieve.radius+1≤10000^(Nat.log 10000 (s.sieve.radius+1)+1) ∧ 0≤binRate r v s ∧ 0≤charge (rules s) v r e s) && priced (rules s) v r e s

def binCost (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab) : ℚ :=
  roundup (charge (rules s) v r e s * binRate r v s * S8EarlyHarmonic.fee s.lowLog s.highLog)

/-- Each harmonic bin can use its own restricted secondary Selberg square. -/
theorem bin_bound (rules : Rules) (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab)
    (ok : binCheck rules r e v s=true) (n q : ℕ) (A : Finset ℕ)
    (hn : 0<n) (hq : 0<q) (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (top : secondaryLimit r e ≤ q)
    (ell : 0<(r.tau:ℝ)*r.lo) (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0≤(amplitude r e:ℝ)) (cur : 0≤(curvature r:ℝ))
    (a0 : 0≤(v.alpha:ℝ)) (a1 : (v.alpha:ℝ)≤1)
    (r1 : 1<(v.big.radius:ℝ)) (gp : 0<(v.big.floor:ℝ)) (g : (v.big.floor:ℝ) ≤ gram (gramSupport (v.big.radius:ℝ) v.big.cut))
    (lr : Real.log v.big.radius ≤ (v.big.logHi:ℝ))
    (aR : 1<(v.small.radius:ℝ)) (ap : 0<(v.small.floor:ℝ)) (ag : (v.small.floor:ℝ) ≤ gram (gramSupport (v.small.radius:ℝ) v.small.cut))
    (la : Real.log v.small.radius ≤ (v.small.logHi:ℝ))
    (qr : (q:ℝ)/(2*n)≤(v.ratio:ℝ))
    (support : ∀ p ∈ A, p ∈ pairSupport (r.kernel n) (gramSupport (v.big.radius:ℝ) v.big.cut) q)
    (range : ∀ p∈A, s.lowN≤p ∧ p<s.highN)
    (weak : ∀ p∈A, (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    ∑ p∈A, S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e) p *
      quotientMass r n (p*q) (fun u=>siftIndicator u q) ≤ ((1-(r.delta:ℝ))*(2*n)/q)*(binCost rules r e v s:ℝ) := by
  simp only [binCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨bg,sg⟩,sec⟩,num⟩,proof⟩ := ok
  obtain ⟨one,up,low,high,lx,ux,depth,pos,hc⟩ := of_decide_eq_true num
  obtain ⟨sz,sc,gp2,gram2⟩ := s.sieve.sound pe sec
  have lowX := (expPoint_sound 16 s.lowLog).2.trans ((Rat.cast_le (K:=ℝ)).mpr lx)
  have upX := ((Rat.cast_le (K:=ℝ)).mpr ux).trans (expPoint_sound 16 s.highLog).1
  push_cast at lowX upX
  let f := S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e)
  have b := S8EarlyHarmonic.residual_bin pe r n q s.sieve.radius s.sieve.cut s.highN s.lowLog s.highLog s.sieve.floor
    v.ratio (charge (rules s) v r e s) A f hn hq hd sz (sc.trans top) gp2 gram2 qr depth hc pos low high
    (fun p hp=>⟨(mem_filter.mp (support p hp)).2.1,lowX.trans (Nat.cast_le.mpr (range p hp).1),
      (Nat.cast_lt.mpr (range p hp).2).trans_le upX,(range p hp).2.le⟩) (by
      intro p hp
      have posp := Nat.cast_pos (α:=ℝ) |>.mpr (mem_filter.mp (support p hp)).2.1.pos
      refine ⟨le_max_left _ _,?_⟩
      have lb := (Real.le_log_iff_exp_le posp).mpr (lowX.trans (Nat.cast_le.mpr (range p hp).1))
      have ub := (Real.log_le_iff_le_exp posp).mpr ((Nat.cast_le.mpr (range p hp).2.le).trans upX)
      cases h : (rules s).corr with
      | none =>
        simpa only [charge,h] using density_sound (rules s).main (rules s).aux pe bg sg (range p hp).2.le
          (support p hp) a0 a1 one (range p hp).1 lb ub ell ell' K cur r1 gp g lr aR ap ag la (weak p hp)
      | some z =>
        have okz : z.check ((rules s).main,(rules s).aux) v r e s=true := by simpa only [priced,h] using proof
        simpa only [charge,h] using ClosedCusp.CofactorAffine.price_sound z (rules s).main (rules s).aux pe
          okz bg sg (range p hp).2.le (support p hp) a0 a1 one (range p hp).1 lb ub ell ell' r1 gp g lr aR ap ag la (weak p hp))
  have del : 0≤1-(r.delta:ℝ) := by linarith [hd.2]
  exact b.trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (roundup_ge _)) (by positivity))

#print axioms bin_bound
end LegendreP2.Proofs.S8CorrelatedBins

-- CorrelatedTree
namespace LegendreP2.Proofs.S8CorrelatedTree
open LegendreP2.Skeleton LegendreP2.Interval G25 H25 K2 K2.PhaseSquareA Finset S9Weighted S9Wide
open S8MixedCell (Cert bill)
open S9Harmonic (FlexSlab secondaryLimit_le)
open S8CorrelatedBins
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

def extra (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (ss : List FlexSlab) : ℚ :=
  (ss.map (binCost rules r e v)).sum

def check (rules : Rules) (v : Cert) (start : ℕ) (ss : List FlexSlab) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && v.proxy.radiusCheck r e && v.proxy.widthCheck r e &&
  v.big.check v.big.cut && v.small.check v.big.cut &&
  decide (v.small.radius≤v.big.radius ∧ 0≤v.alpha ∧ v.alpha≤1 ∧
    (start:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo ∧
    bill v r e hi+(r.tau*hi)*extra rules r e v ss ≤ e.height) &&
  (FlexTail.chain v.big.cut start ss && ss.all fun s=> binCheck rules r e v s && decide (0≤binCost rules r e v s))

private theorem log_upper {v : SecondaryGram.Quote} {cap : ℕ} (tested : v.check cap=true) (r1 : 1<(v.radius:ℝ)) :
    Real.log v.radius ≤ (v.logHi:ℝ) := by
  obtain ⟨_,_,_,_,_,up,_⟩ := of_decide_eq_true tested
  exact S8FastLog.upper_sound (by exact_mod_cast (zero_lt_one.trans r1)) up

private theorem finish (r : BandRow) (n q : ℕ) (C H F h : ℝ)
    (hn : 0<n) (hq : 0<q) (d1 : (r.delta:ℝ)≤1/2) (ell : 0<(r.tau:ℝ)*logX n)
    (bound : (r.tau:ℝ)*logX n ≤ H) (fp : 0≤F) (cost : C+H*F ≤ h) :
    r.unitMass n*C/q + ((1-(r.delta:ℝ))*(2*n)/q)*F ≤ r.unitMass n*h/q := by
  have d : 0≤1-(r.delta:ℝ) := by linarith
  let E := (r.tau:ℝ)*logX n
  have M : 0≤r.unitMass n/(q:ℝ) := by
    change 0≤((1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*logX n))/(q:ℝ);positivity
  have expr : (1-(r.delta:ℝ))*(2*n)/(q:ℝ) = r.unitMass n/q*E := by
    change _ = ((1-(r.delta:ℝ))*(2*n)/E)/(q:ℝ)*E
    field_simp [show E≠0 from ell.ne',(Nat.cast_pos.mpr hq : 0<(q:ℝ)).ne'] <;> ring
  rw [expr]
  calc
    _ = r.unitMass n/q*(C+E*F) := by ring
    _ ≤ r.unitMass n/q*h := mul_le_mul_of_nonneg_left ((add_le_add (le_refl C) (mul_le_mul_of_nonneg_right bound fp)).trans cost) M
    _ = r.unitMass n*h/q := by ring
theorem leaf (rules : Rules) (pe : LegendreInputs.PrimeEstimates) (v : Cert) (start : ℕ) (ss : List FlexSlab) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi=some hi) (tested : check rules v start ss r hi e=true) (n : ℕ) (hn : 1≤n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y) : singletonPaid r n e := by
  classical
  simp only [check,Bool.and_eq_true] at tested
  obtain ⟨⟨⟨⟨⟨⟨geo,rad⟩,wid⟩,main⟩,aux⟩,all⟩,chain,allBins⟩ := tested
  obtain ⟨leR,a0,a1,az,pay⟩ := of_decide_eq_true all
  obtain ⟨bigSize,_,bigPos,bigGram⟩ := SecondaryGram.Quote.sound pe main
  obtain ⟨smallSize,leC,smallPos,smallGram⟩ := SecondaryGram.Quote.sound pe aux

  have hr : 1<(v.big.radius:ℝ) := by exact_mod_cast bigSize
  have haR : 1<(v.small.radius:ℝ) := by exact_mod_cast smallSize
  have BL := log_upper main hr
  have AL := log_upper aux haR
  obtain ⟨C2,_,_,_,_,_,_⟩ := of_decide_eq_true main
  have ag : 0≤(v.alpha:ℝ) := Rat.cast_nonneg.mpr a0
  have ag' : (v.alpha:ℝ)≤1 := by exact_mod_cast a1
  have good (s : FlexSlab) (hs : s∈ss) : binCheck rules r e v s=true ∧ 0≤binCost rules r e v s := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp allBins s hs
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  simp only [Quote.radiusCheck,decide_eq_true_eq,Cert.proxy] at rad
  simp only [Quote.widthCheck,decide_eq_true_eq,Cert.proxy] at wid
  have ellmin : 0 < (r.tau:ℝ)*r.lo := mul_pos (Rat.cast_pos.mpr ht) (Rat.cast_pos.mpr hl)
  have K0 : 0 ≤ (amplitude r e:ℝ) := (Rat.cast_pos.mpr hamp).le
  have dpos : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2 := by refine ⟨Rat.cast_pos.mpr hd,?_⟩; simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hd')
  have zExp : Real.exp ((r.tau:ℝ)*r.a*r.lo) ≤ (r.kernel n).z := by
    change _ ≤ r.cut n r.a
    rw [cut_exponential,mul_right_comm (r.tau:ℝ) (logX n) (r.a:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1 (mul_nonneg (Rat.cast_pos.mpr ht).le (Rat.cast_nonneg.mpr ha)))
  have z0 := ((Rat.cast_le (K:=ℝ)).mpr az).trans (expPoint_sound 16 (r.tau*r.a*r.lo)).1
  push_cast at z0
  have atZ := z0.trans zExp
  intro q hp hlow
  have mem : InCell r n e q := ⟨hp,hlow⟩
  have prime := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp)
  obtain ⟨hz,hy⟩ := domain q mem
  have dom := MomentDomainA.verify (R := (v.big.cut:ℚ)) (Q := v.ratio) hh hn hc mem hl ht ha
    he0 he1 hx hcur (Nat.cast_nonneg _) (of_decide_eq_true wid).1.le (of_decide_eq_true rad).1 (of_decide_eq_true rad).2 (of_decide_eq_true wid).2
  let A := pairSupport (r.kernel n) (gramSupport (v.big.radius:ℝ) v.big.cut) q
  let f := S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e)
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have lower (p : ℕ) (m : p∈A) : start≤p := Nat.cast_le.mp (atZ.trans (mem_filter.mp m).2.2.1)
  have upper (p : ℕ) (m : p∈A) : p<v.big.cut := by
    have pr := (mem_filter.mp m).2.1
    exact Nat.cast_lt.mp ((mem_filter.mp (mem_filter.mp m).1).2.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,dvd_rfl,pr.ne_zero⟩))
  have atCut (p : ℕ) (m : p∈A) : p∈pairSupport (r.kernel n) (gramSupport (v.big.cut:ℝ) v.big.cut) q :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (Nat.cast_lt.mpr (upper p m))),
      (mem_filter.mp (mem_filter.mp m).1).2⟩,(mem_filter.mp m).2⟩
  have cap := FlexTail.sum_slabs ss start v.big.cut chain A (fun p=>f p*quotientMass r n (p*q) (fun z=>siftIndicator z q)) X
    (fun s=>(binCost rules r e v s:ℝ)) lower upper (by
      intro s hs J sub on
      exact bin_bound rules pe r e v s (good s hs).1 n q J hn prime.pos dpos (secondaryLimit_le mem hc ht.le he0)
        ellmin dom.ell_lo K0 (Rat.cast_nonneg.mpr hcur) ag ag' hr (Rat.cast_pos.mpr bigPos) bigGram BL
        haR (Rat.cast_pos.mpr smallPos) smallGram AL dom.quotient (fun p hp=>sub hp) on
        (fun p hp=>by simpa [curvature] using dom.prime_weight p (by simpa only [Rat.cast_natCast] using atCut p (sub hp))))
  have listEq : (extra rules r e v ss:ℝ)=(ss.map fun s=>(binCost rules r e v s:ℝ)).sum := by
    unfold extra;push_cast;simp [Function.comp_def]
  have e0 : 0≤(extra rules r e v ss:ℝ) := by
    rw [listEq];apply List.sum_nonneg;intro a ma
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ma
    exact Rat.cast_nonneg.mpr (good s hs).2
  rw [←listEq] at cap
  have core := S8Mixed.core pe r n q v.big.radius v.big.cut v.small.radius v.small.cut hn ⟨prime,hz,hy⟩ hk dpos (by omega) (by omega) leR leC
    ⟨Nat.cast_pos.mpr (by omega),by simpa only [Rat.cast_natCast] using dom.cut⟩ v.alpha (amplitude r e) v.ratio v.big.floor v.small.floor ((r.tau:ℝ)*hi) (bill v r e hi)
    ag ag' K0 dom.amp (Rat.cast_pos.mpr bigPos) bigGram (Rat.cast_pos.mpr smallPos) smallGram dom.ell_pos dom.ell_hi dom.quotient
    (by unfold bill;push_cast;rfl)
  apply (core.trans (add_le_add le_rfl cap)).trans
  apply finish r n q _ _ _ _ hn prime.pos dpos.2 dom.ell_pos dom.ell_hi e0
  exact_mod_cast pay
inductive Tree where
  | leaf (rules : Rules) (v : Cert) (start : ℕ) (ss : List FlexSlab)
  | split (l h : Tree)

def verify : Tree → BandRow → ℚ → AbelStep → Bool
  | .leaf rules v start ss,r,h,e => check rules v start ss r h e
  | .split l u,r,h,e => let m:=(r.lo+h)/2; verify l (restrictWindow r r.lo m) m e && verify u (restrictWindow r m h) h e

theorem treeSound (pe : LegendreInputs.PrimeEstimates) (t : Tree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : verify t r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf rules v start ss => exact leaf rules pe v start ss hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [verify,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

/-- Physical pointwise fee on any admissible Greaves interval from a finite Q5 tree. -/
theorem priceJob (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (j : BlockJob) (e : AbelStep)
    (hi : ℚ) (t : Tree) (hh : r.hi=some hi) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (check : verify t r hi e = true) : PrimeHeightJob r j e := by
  intro n hn hc q hq hs
  have hk := (G21.band_geometry r n hn hc geo degree).1
  have paid := treeSound pe t hh check n hn hc hk (by
    intro p hp
    have a : r.cut n r.a ≤ r.cut n e.lo := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast lo)
    have b : r.cut n e.hi ≤ r.cut n r.U := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast up)
    exact ⟨a.trans hp.2, ((G22.mem_primesLT_iff.mp hp.1).2).trans_le b⟩)
  rw [point]
  simpa only [OuterKernel.remainderAt,add_zero] using paid q hq hs

#print axioms treeSound
#print axioms priceJob
end LegendreP2.Proofs.S8CorrelatedTree

-- CorrelatedWindow

namespace LegendreP2.Proofs.S8CorrelatedTree
open LegendreP2.Skeleton H25

/-- Compose children whose numerical midpoint and parent intervals have already been normalized. -/
theorem windowNode (r : BandRow) (l m h : ℚ) (e : AbelStep) (t u : Tree)
    (mid : (l+h)/2=m)
    (left : verify t (restrictWindow r l m) m e=true)
    (right : verify u (restrictWindow r m h) h e=true) :
    verify (.split t u) (restrictWindow r l h) h e=true := by
  simp only [verify,Bool.and_eq_true]
  change verify t (restrictWindow r l ((l+h)/2)) ((l+h)/2) e=true ∧
    verify u (restrictWindow r ((l+h)/2) h) h e=true
  rw [mid];exact ⟨left,right⟩

#print axioms windowNode
end LegendreP2.Proofs.S8CorrelatedTree
