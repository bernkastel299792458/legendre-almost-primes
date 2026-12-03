import NestedBins
import CofactorMixedTree
namespace LegendreP2.Proofs.S8ThreeTree
open LegendreP2.Skeleton LegendreP2.Interval G25 H25 K2 K2.PhaseSquareA Finset S9Weighted S9Wide
open S9Harmonic (FlexSlab secondaryLimit_le)
open S8ThreeBin (Chart FloorValid support)
open private log_upper finish from CofactorMixedTree
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

structure Cert extends Chart where
  ratio : ℚ

abbrev Rules := FlexSlab → S8ThreeBin.Rules

def Cert.proxy (v : Cert) : Quote := ⟨v.big.cut,0,0,0,0,0,0,v.ratio⟩

def bill (v : Cert) (r : BandRow) (e : AbelStep) (hi : ℚ) : ℚ :=
  let R := (v.big.radius:ℚ); let A := (v.mid.radius:ℚ); let D := (v.small.radius:ℚ)
  let a := v.alpha;let b:=v.beta;let g:=v.big.floor;let W:=(1-b)*A+b*D
  amplitude r e*(r.tau*hi)*((1-a^2)/g+a^2*(1-b^2)/v.mid.floor+(a*b)^2/v.small.floor+
    (v.ratio^2*((1-a)^2*(Q5.PhaseUniform.phaseCostU v.big.radius*R^4/g^2)/(4*r.delta))+
      v.ratio*(2*a*(1-a)*R*W+a^2*W^2))/(1-r.delta))

def binCost (t : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab) :=
  S8ThreeBin.cost (t s) v.toChart r e s v.ratio

def binCheck (t : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab) :=
  S8ThreeBin.check (t s) v.toChart r e s v.ratio

private theorem supportNested {x y : SecondaryGram.Quote} (rr : x.radius≤y.radius) (cc : x.cut≤y.cut) :
    support x ⊆ support y := by
  intro d dm
  obtain ⟨ran,pos,sq,fac⟩ := mem_filter.mp dm
  apply mem_filter.mpr
  exact ⟨mem_range.mpr ((mem_range.mp ran).trans_le (by simpa using rr)),pos,sq,
    fun p h => (fac p h).trans_le (Nat.cast_le.mpr cc)⟩

private theorem floorValid {v : SecondaryGram.Quote} {bound : ℕ}
    (pe : LegendreInputs.PrimeEstimates) (ok : v.check bound=true) : FloorValid v := by
  obtain ⟨hr,_,hp,hg⟩ := SecondaryGram.Quote.sound pe ok
  have one : 1 < (v.radius:ℝ) := by exact_mod_cast hr
  exact ⟨one,Rat.cast_pos.mpr hp,hg,log_upper ok one⟩

def extra (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (ss : List FlexSlab) : ℚ :=
  (ss.map (binCost rules r e v)).sum

def check (rules : Rules) (v : Cert) (start : ℕ) (ss : List FlexSlab) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && v.proxy.radiusCheck r e && v.proxy.widthCheck r e &&
  v.big.check v.big.cut && v.mid.check v.big.cut && v.small.check v.mid.cut &&
  decide (v.mid.radius≤v.big.radius ∧ v.small.radius≤v.mid.radius ∧ 0≤v.alpha ∧ v.alpha≤1 ∧ 0≤v.beta ∧ v.beta≤1 ∧
    (start:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo ∧
    bill v r e hi+(r.tau*hi)*extra rules r e v ss ≤ e.height) &&
  (FlexTail.chain v.big.cut start ss && ss.all fun s=> binCheck rules r e v s && decide (0≤binCost rules r e v s))

theorem leaf (rules : Rules) (pe : LegendreInputs.PrimeEstimates) (v : Cert) (start : ℕ) (ss : List FlexSlab) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi=some hi) (tested : check rules v start ss r hi e=true) (n : ℕ) (hn : 1≤n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y) : singletonPaid r n e := by
  classical
  simp only [check,Bool.and_eq_true] at tested
  obtain ⟨⟨⟨⟨⟨⟨⟨geo,rad⟩,wid⟩,main⟩,middle⟩,small⟩,all⟩,chain,allBins⟩ := tested
  obtain ⟨leR,leA,a0,a1,b0,b1,az,pay⟩ := of_decide_eq_true all
  obtain ⟨szR,_,_,_⟩ := SecondaryGram.Quote.sound pe main
  obtain ⟨szA,cutA,_,_⟩ := SecondaryGram.Quote.sound pe middle
  obtain ⟨szD,cutD,_,_⟩ := SecondaryGram.Quote.sound pe small
  obtain ⟨C2,_,_,_,_,_,_⟩ := of_decide_eq_true main
  have big := floorValid pe main
  have mid := floorValid pe middle
  have low := floorValid pe small
  have st := supportNested (x:=v.mid) (y:=v.big) leR cutA
  have tu := supportNested (x:=v.small) (y:=v.mid) leA cutD
  have ag : 0≤(v.alpha:ℝ) := Rat.cast_nonneg.mpr a0
  have ag' : (v.alpha:ℝ)≤1 := by exact_mod_cast a1
  have bg : 0≤(v.beta:ℝ) := Rat.cast_nonneg.mpr b0
  have bg' : (v.beta:ℝ)≤1 := by exact_mod_cast b1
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
  let f := S8Mixed.shortfall (r.kernel n) (S8ThreeBin.weights v.toChart) (amplitude r e)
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
      exact S8ThreeBin.bin_bound (rules s) v.toChart r e s v.ratio pe (good s hs).1 n q J hn prime.pos dpos
        (secondaryLimit_le mem hc ht.le he0) ellmin dom.ell_lo K0 (Rat.cast_nonneg.mpr hcur)
        ag ag' bg bg' big mid low tu dom.quotient (fun p hp=>sub hp) on
        (fun p hp=>by simpa [curvature] using dom.prime_weight p (by simpa only [Rat.cast_natCast] using atCut p (sub hp))))
  have listEq : (extra rules r e v ss:ℝ)=(ss.map fun s=>(binCost rules r e v s:ℝ)).sum := by
    unfold extra;push_cast;simp [Function.comp_def]
  have e0 : 0≤(extra rules r e v ss:ℝ) := by
    rw [listEq];apply List.sum_nonneg;intro a ma
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ma
    exact Rat.cast_nonneg.mpr (good s hs).2
  rw [←listEq] at cap
  have core := S8Mixed.threeCore pe r n q v.big.radius v.big.cut v.mid.radius v.mid.cut v.small.radius v.small.cut
    hn ⟨prime,hz,hy⟩ hk dpos (by omega) (by omega) (by omega) st tu
    ⟨Nat.cast_pos.mpr (by omega),by simpa only [Rat.cast_natCast] using dom.cut⟩
    v.alpha v.beta (amplitude r e) v.ratio v.big.floor v.mid.floor v.small.floor ((r.tau:ℝ)*hi) (bill v r e hi)
    ag ag' bg bg' K0 dom.amp big.positive big.gram mid.positive mid.gram low.positive low.gram
    dom.ell_pos dom.ell_hi dom.quotient (by unfold bill;push_cast;rfl)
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
end LegendreP2.Proofs.S8ThreeTree
