import S9High.FlexChain
import SecondaryRestricted
import S9High.OpenTree
import LegendreP2.Proofs.G21.Band
import S9High.GlobalAbel
import S9High.PrimaryGram
import S9High.PrimaryPhase
import S9High.OpenRates
namespace LegendreP2.Proofs.S8FlexTree
open LegendreP2.Proofs.S9Weighted LegendreP2.Proofs.S9Wide
open S9Harmonic (FlexSlab)
open S9OpenRates (depth secondaryGram phaseRate phaseRate_nonneg unitRate binCost restrictedFacts)
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval Finset
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K3
open LegendreP2.Proofs.S9LinearCheck (sec secG secLog)
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
open private outer_of_sum restrictedDensity from S9High.OpenTree
def mark (v : ResidualQuote) (ss : List FlexSlab) (r : BandRow) (e : AbelStep) : Bool :=
  let w := v.base
  let y := (expPoint 16 (r.tau*r.a*r.lo)).lo
  decide ((v.m:ℚ) ≤ y ∧ v.m ∈ starts ∧ 1 < v.P ∧ v.m ≤ v.P ∧ v.P ≤ v.base.R ∧ w.rho=524288/524287 ∧
    (v.P:ℚ) ≤ (expPoint 16 v.logPHi).lo ∧
    S8PrimaryGram.check w.R v.P w.logLo w.logHi v.logPLo w.gram=true) &&
    (FlexTail.chain v.P 524288 ss && ss.all (fun s => s.check r e v && decide (0 ≤ s.cost r e v)))

def extra (ss : List FlexSlab) (r : BandRow) (e : AbelStep) (v : ResidualQuote) : ℚ :=
  (ss.map fun s => s.cost r e v).sum

private def unit (s : SecondaryGram.Quote) (v : ResidualQuote) (r : BandRow) (b : Band) :=
  S8Secondary.rate r s.radius b.a b.b s.floor v.base.ratio
private def fee (s : SecondaryGram.Quote) (v : ResidualQuote) (r : BandRow) (e : AbelStep) (b : Band) :=
  if v.P ≤ b.a ∨ (b.b:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo then (0:ℚ)
  else roundup (density v r e b * unit s v r b)
private def tariff (s : SecondaryGram.Quote) (v : ResidualQuote) (r : BandRow) (e : AbelStep) :=
  ((cells v.m).map (fun b => (b.count:ℚ)*fee s v r e b)).sum

def price (s0 : SecondaryGram.Quote) (v : ResidualQuote) (ss : List FlexSlab) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let w := v.base
  s0.check (S9Harmonic.secondaryLimit r e) && decide (0 ≤ S8Secondary.phase r s0.radius s0.floor w.ratio ∧
    amplitude r e*(r.tau*hi)*(1/w.gram+S8PrimaryPhase.cost w.R v.P*((w.R:ℚ)^2*w.ratio)^2/
      (4*r.delta*(1-r.delta)*w.gram^2))+(r.tau*hi)*(tariff s0 v r e+extra ss r e v) ≤ e.height)

inductive Tree where
  | leaf (s0 : SecondaryGram.Quote) (v : ResidualQuote) (ss : List FlexSlab)
  | split (left right : Tree)

def check (s0 : SecondaryGram.Quote) (v : ResidualQuote) (ss : List FlexSlab) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && S9OpenTree.primary v.base && ({v.base with R := v.P} : Quote).radiusCheck r e &&
    mark v ss r e && v.base.widthCheck r e && price s0 v ss r hi e
def treeCheck4 : Tree → BandRow → ℚ → AbelStep → Bool
  | .leaf s0 v ss, r, hi, e => check s0 v ss r hi e
  | .split l h, r, hi, e =>
    let m := (r.lo+hi)/2
    treeCheck4 l (restrictWindow r r.lo m) m e && treeCheck4 h (restrictWindow r m hi) hi e

theorem leafSound (pe : LegendreInputs.PrimeEstimates) (s0 : SecondaryGram.Quote) (v : ResidualQuote) (ss : List FlexSlab)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : check s0 v ss r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  let w := v.base
  let c := S8PrimaryPhase.cost w.R v.P
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,markOk⟩,width⟩,budget⟩ := ok
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  obtain ⟨r2,gp0,loE,hiE⟩ := of_decide_eq_true gr
  have r1 : 1 < (w.R:ℝ) := by exact_mod_cast r2
  have gpos : 0 < (w.gram:ℝ) := Rat.cast_pos.mpr gp0
  have upperExp := ((Rat.cast_le (K:=ℝ)).mpr hiE).trans (expPoint_sound 16 w.logHi).1
  have logHi : Real.log (w.R:ℝ) ≤ (w.logHi:ℝ) := (Real.log_le_iff_le_exp (zero_lt_one.trans r1)).mpr (by exact_mod_cast upperExp)
  have hcost : 0 ≤ c := S8PrimaryPhase.nonneg w.R v.P
  simp only [Quote.radiusCheck,decide_eq_true_eq] at radius
  simp only [Quote.widthCheck,decide_eq_true_eq] at width


  simp only [mark,Bool.and_eq_true] at markOk
  obtain ⟨markOk,chainTail,checks⟩ := markOk
  have good (s : FlexSlab) (hs : s ∈ ss) : s.check r e v = true ∧ 0 ≤ s.cost r e v := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using (List.all_eq_true.mp checks s hs)
  obtain ⟨mLo,startsOk,cp,mc,cr,rho,cUpper,restrictedOk⟩ := of_decide_eq_true markOk
  simp only [price,Bool.and_eq_true,decide_eq_true_eq] at budget
  obtain ⟨secOk,phOK,pay⟩ := budget
  obtain ⟨s2,sle,gp,secGram⟩ := s0.sound pe secOk
  have gramLo : (w.gram:ℝ) ≤ gram (gramSupport (w.R:ℝ) v.P) := by
    have a := (expPoint_sound 16 w.logLo).2.trans ((Rat.cast_le (K := ℝ)).mpr loE)
    push_cast at a
    have lx : (w.logLo:ℝ) ≤ Real.log w.R := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) a
    exact S8PrimaryGram.sound pe cp cr lx logHi restrictedOk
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
  have lim := S9Harmonic.secondaryLimit_le mem hc ht.le he0
  have sc : s0.cut ≤ q := sle.trans lim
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
  obtain ⟨chainOk,binOk⟩ := wideMesh _ startsOk
  have baseRates (b : Band) (hb : b ∈ cells v.m) : 0 ≤ (roundup (density v r e b * unit s0 v r b):ℝ) ∧ ∀ p ∈ A, b.a≤p → p<b.b → coeff p*mass p ≤ X*(roundup (density v r e b * unit s0 v r b):ℝ) := by
    have ok := binOk b hb
    have ds : 0 ≤ (density v r e b:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
    have un : 0 ≤ (unit s0 v r b:ℝ) := by
      have sg := (Rat.cast_pos (K := ℝ)).mpr gp
      have hphi := (Rat.cast_nonneg (K:=ℝ)).mpr phOK
      unfold unit S8Secondary.rate
      push_cast only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_mul]
      positivity
    have round := (Rat.cast_le (K := ℝ)).mpr (roundup_ge (density v r e b*unit s0 v r b))
    rw [Rat.cast_mul] at round
    refine ⟨(mul_nonneg ds un).trans round,?_⟩
    intro p hp a bnd
    have shape := dom.prime_weight p (by simpa only [Rat.cast_natCast] using atCut p hp)
    have weak : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2 := by
      simpa [curvature] using shape
    have d := restrictedDensity ok hp a bnd ellmin dom.ell_lo K0 (Rat.cast_nonneg.mpr hcur) r1 gpos gramLo logHi weak
    have u := S8Secondary.finitePair r n p q s0.radius s0.cut b.a b.b s0.floor w.ratio hn prime.pos
      (by have t := (Band.facts ok).1; omega) a bnd s2 sc gp secGram dpos dom.quotient
    calc
      _ ≤ coeff p*(X*(unit s0 v r b:ℝ)) := mul_le_mul_of_nonneg_left u (le_max_left _ _)
      _ ≤ (density v r e b:ℝ)*(X*(unit s0 v r b:ℝ)) := mul_le_mul_of_nonneg_right d (mul_nonneg xp un)
      _ = X*((density v r e b:ℝ)*(unit s0 v r b:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left round xp
  have rates (b : Band) (hb : b ∈ cells v.m) :
      0 ≤ (fee s0 v r e b:ℝ) ∧ ∀ p ∈ A, b.a ≤ p → p < b.b →
        coeff p*mass p ≤ X*(fee s0 v r e b:ℝ) := by
    by_cases skip : v.P ≤ b.a ∨ (b.b:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo
    · have eq : fee s0 v r e b = 0 := ite_eq_left skip
      refine ⟨by rw [eq]; norm_num,fun p hp ha hb => ?_⟩
      rcases skip with after | before
      · exact False.elim ((not_lt_of_ge (after.trans ha)) (bounded p hp))
      · have lowB := ((Rat.cast_le (K:=ℝ)).mpr before).trans (zbox.trans (zExp.trans (Finset.mem_filter.mp hp).2.2.1))
        have stop : b.b ≤ p := by exact_mod_cast lowB
        omega
    · simpa only [fee,ite_eq_right skip] using baseRates b hb
  have listEq : (tariff s0 v r e:ℝ) = ((cells v.m).map fun b => (b.count:ℝ)*(fee s0 v r e b:ℝ)).sum := by
    unfold tariff
    push_cast
    simp [Function.comp_def]
  let B := A.filter (· < 524288)
  let H := A.filter (fun p => ¬ p < 524288)
  have bA : B ⊆ A := Finset.filter_subset _ _
  have hA : H ⊆ A := Finset.filter_subset _ _
  have baseCap := sum_bands (cells v.m) 524288 v.m chainOk binOk B (fun p => coeff p*mass p)
    (fun b => (fee s0 v r e b:ℝ)) X xp (fun p hp => pp p (bA hp)) (fun p hp => low p (bA hp))
    (fun p hp high => False.elim ((not_lt_of_ge high) (Finset.mem_filter.mp hp).2))
    (fun b hb => ⟨(rates b hb).1, fun p hp => (rates b hb).2 p (bA hp)⟩)

  have highCap := FlexTail.sum_slabs ss 524288 v.P chainTail H (fun p => coeff p*mass p) X
    (fun s => (s.cost r e v:ℝ)) (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
    (fun p hp => bounded p (hA hp)) (by
      intro s hs J hJ interval
      have sub : J ⊆ A := hJ.trans hA
      exact S9Harmonic.flex_bound s pe (good s hs).1 n q J hn prime.pos dpos lim ellmin dom.ell_lo K0
        (Rat.cast_nonneg.mpr hcur) r1 gpos gramLo logHi dom.quotient (fun p hp => sub hp) interval
        (fun p hp => by simpa [curvature] using dom.prime_weight p (by simpa only [Rat.cast_natCast] using atCut p (sub hp))))
  have exEq : (extra ss r e v:ℝ) = (ss.map fun s => (s.cost r e v:ℝ)).sum := by
    unfold extra
    push_cast
    simp [Function.comp_def]
  have ex0 : 0 ≤ (extra ss r e v:ℝ) := by
    rw [exEq]
    apply List.sum_nonneg
    intro a ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact Rat.cast_nonneg.mpr (good s hs).2
  have f0 : 0 ≤ (tariff s0 v r e:ℝ) := by
    rw [listEq]
    apply List.sum_nonneg
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (Nat.cast_nonneg _) (rates b hb).1
  apply outer_of_sum r e n q (w.R:ℝ) v.P (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ) ((r.tau:ℝ)*hi) c ((tariff s0 v r e:ℝ) + (extra ss r e v:ℝ))
    (Rat.cast_nonneg.mpr hcost) hn prime hk hz hy dpos r1 (Nat.cast_pos.mpr (by omega)) (by simpa only [Rat.cast_natCast] using dom.cut) dom.amp K0 gpos gramLo
    dom.ell_pos dom.ell_hi dom.quotient (add_nonneg f0 ex0)
  · rw [residualPairs_price r n q prime.pos hk hy (w.R:ℝ) v.P (amplitude r e:ℝ) dom.amp,listEq,exEq,mul_add]
    change ∑ p ∈ A, coeff p*mass p ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not A (· < 524288)]
    exact add_le_add baseCap highCap
  · exact S8PrimaryPhase.bound w.R v.P (by omega) r n q hn prime.pos dpos
  · exact budget'
theorem treeSound (pe : LegendreInputs.PrimeEstimates) (t : Tree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : treeCheck4 t r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf s0 v ss => exact leafSound pe s0 v ss hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [treeCheck4,Bool.and_eq_true] at ok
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
    (check : treeCheck4 t r hi e = true) : PrimeHeightJob r j e := by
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
end LegendreP2.Proofs.S8FlexTree
