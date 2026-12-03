import LegendreP2.Proofs.K2.SquareCharge
import LegendreP2.Proofs.K2.Domain
import LegendreP2.Proofs.K2.GramFloor
import LegendreP2.Proofs.K2.FiniteMoment
import LegendreP2.Proofs.H25.PrefixSlabBatch
import LegendreP2.Proofs.H25.PrefixBank

/-! S9 §5, L9. Rational leaf certificates (Quote / ResidualQuote) and bisection trees in L for a frozen square cell; soundness gives PaidIndex.
Ported verbatim (namespace renamed) from the H25A task by work/port.py. -/

-- ==== from H25A FutureSquare26Part04.lean lines 123-198 ====
namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

structure Quote where
  R : ℕ
  cube : ℕ
  gram : ℚ
  logHi : ℚ
  logLo : ℚ
  eta : ℚ
  rho : ℚ
  ratio : ℚ
  deriving Repr

def curvature (r : BandRow) : ℚ := r.curve * 9 * (r.U - 1/3)

def amplitude (r : BandRow) (e : AbelStep) : ℚ :=
  r.U-r.V-min (r.U-r.V) (min (e.lo-r.V) (curvature r * e.lo^2))

def geometryCheck (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  decide (0 < r.lo ∧ r.lo ≤ hi ∧ 0 < r.tau ∧ 0 < r.delta ∧ r.delta ≤ 1/2 ∧
    0 ≤ r.a ∧ 0 ≤ e.lo ∧ e.lo ≤ e.hi ∧ e.hi ≤ 1 ∧ 0 ≤ 1/2-r.tau*e.hi ∧
    0 ≤ curvature r ∧ 0 < amplitude r e)

def Quote.gramCheck (w : Quote) : Bool :=
  decide (20000000 ≤ w.R ∧ w.R ≤ 55000000 ∧ 0 < w.cube ∧ w.cube^3 ≤ w.R ∧
    0 < w.gram ∧ 0 ≤ w.logLo ∧ w.logLo ≤ w.logHi ∧
    (expPoint 16 w.logLo).hi ≤ (w.R:ℚ) ∧ (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo ∧
    w.gram ≤ w.logLo + 333/250 - 12/(w.cube:ℚ))

def Quote.radiusCheck (w : Quote) (r : BandRow) (e : AbelStep) : Bool :=
  let ell := r.tau*r.lo
  decide ((w.R:ℚ) ≤ (expPoint 16 (ell*e.lo)).lo ∧
    (w.R:ℚ) ≤ (expPoint 16 (ell*((1-e.hi)/2))).lo)

def Quote.markCheck (w : Quote) (r : BandRow) (e : AbelStep) : Bool :=
  let ell := r.tau*r.lo
  let z := ell*r.a
  let low := (expPoint 16 z).lo
  decide (1 < low ∧ 1 ≤ w.rho ∧ low ≤ w.rho*(low-1) ∧
    0 ≤ w.eta ∧ curvature r ≤ amplitude r e*w.eta^2 ∧ z ≤ w.logHi ∧
    w.eta*z/ell ≤ 1-w.rho*(w.logHi-z+37/25)/w.gram ∧
    w.eta*w.logHi/ell ≤ 1-w.rho*(37/25)/w.gram)

def Quote.widthCheck (w : Quote) (r : BandRow) (e : AbelStep) : Bool :=
  let t := (1/2-r.tau*e.hi)*r.lo
  decide (0 < w.ratio ∧ 1 ≤ 2*w.ratio*(expPoint 16 t).lo)

def Quote.budgetCheck (w : Quote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  decide (amplitude r e*(r.tau*hi)*
    (1/w.gram + (3/10)*((w.R:ℚ)^2*w.ratio)^2 /
      (4*r.delta*(1-r.delta)*w.gram^2)) ≤ e.height)

def Quote.check (w : Quote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && w.gramCheck && w.radiusCheck r e && w.markCheck r e &&
    w.widthCheck r e && w.budgetCheck r hi e

inductive Tree
  | leaf (w : Quote)
  | split (left right : Tree)
  deriving Repr

def Tree.check : Tree → BandRow → ℚ → AbelStep → Bool
  | .leaf w, r, hi, e => w.check r hi e
  | .split l h, r, hi, e =>
    let m := (r.lo+hi)/2
    l.check (restrictWindow r r.lo m) m e && h.check (restrictWindow r m hi) hi e

def Tree.atIndex (t : Tree) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some c,some hi => t.check (frozenRow i).band hi (rowStep i c)
  | _,_ => false

end LegendreP2.Proofs.K2.MomentSquareA

-- ==== from H25A FutureSquare26Part04.lean lines 2664-2700 ====
namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def momentMin (c : ℚ) : ℕ := if c = 28/125 then 100000 else 4000000

theorem momentMin_gt_one (c : ℚ) : 1 < momentMin c := by
  unfold momentMin
  split <;> decide

def Quote.gramCheckAt (w : Quote) (c : ℚ) : Bool :=
  decide (momentMin c ≤ w.R ∧ w.R ≤ 104060400 ∧ 0 < w.cube ∧ w.cube^3 ≤ w.R ∧
    0 < w.gram ∧ 0 ≤ w.logLo ∧ w.logLo ≤ w.logHi ∧
    (expPoint 16 w.logLo).hi ≤ (w.R:ℚ) ∧ (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo ∧
    w.gram ≤ w.logLo + 333/250 - 12/(w.cube:ℚ))

def Quote.budgetCheckAt (w : Quote) (c : ℚ) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  decide (amplitude r e*(r.tau*hi)*
    (1/w.gram + c*((w.R:ℚ)^2*w.ratio)^2 /
      (4*r.delta*(1-r.delta)*w.gram^2)) ≤ e.height)

def Quote.checkAt (w : Quote) (c : ℚ) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && w.gramCheckAt c && w.radiusCheck r e && w.markCheck r e &&
    w.widthCheck r e && w.budgetCheckAt c r hi e

def Tree.checkAt : Tree → ℚ → BandRow → ℚ → AbelStep → Bool
  | .leaf w, c, r, hi, e => w.checkAt c r hi e
  | .split l h, c, r, hi, e =>
    let m := (r.lo+hi)/2
    l.checkAt c (restrictWindow r r.lo m) m e && h.checkAt c (restrictWindow r m hi) hi e

def Tree.atIndexAt (t : Tree) (c : ℚ) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some code,some hi => t.checkAt c (frozenRow i).band hi (rowStep i code)
  | _,_ => false
end LegendreP2.Proofs.K2.MomentSquareA

-- ==== from H25A FutureSquare26Part04.lean lines 19984-20045 ====
namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- The possible residual primes lie in [m,P). Outside this range the
affine discount is nonnegative. Inside it the deficit is at most eps. -/
structure ResidualQuote where
  base : Quote
  m : ℕ
  P : ℕ
  logPLo : ℚ
  logPHi : ℚ
  eps : ℚ
  deriving Repr

def ResidualQuote.markCheck (v : ResidualQuote) (r : BandRow) (e : AbelStep) : Bool :=
  let w := v.base
  let ell := r.tau*r.lo
  let z := ell*r.a
  let low := (expPoint 16 z).lo
  let aff := fun x => 1-w.rho*(w.logHi-x+37/25)/w.gram-w.eta*x/ell
  decide (11 < low ∧ 1 ≤ w.rho ∧ low ≤ w.rho*(low-1) ∧
    0 ≤ w.eta ∧ curvature r ≤ amplitude r e*w.eta^2 ∧ z ≤ w.logHi ∧
    (v.m:ℚ) ≤ low ∧ v.m ≤ v.P ∧ 1 < v.P ∧ v.P ≤ 2000 ∧ 0 ≤ v.logPHi ∧
    (expPoint 16 v.logPLo).hi ≤ (v.P:ℚ) ∧ (v.P:ℚ) ≤ (expPoint 16 v.logPHi).lo ∧
    0 ≤ v.eps ∧ -v.eps ≤ aff z ∧ 0 ≤ aff v.logPLo ∧ 0 ≤ aff w.logHi)

def ResidualQuote.discount (v : ResidualQuote) (r : BandRow) (e : AbelStep) : ℚ :=
  2*amplitude r e*v.base.eta*(v.logPHi/(r.tau*r.lo))*v.eps

def ResidualQuote.budgetCheck (v : ResidualQuote) (c : ℚ) (r : BandRow) (hi : ℚ)
    (e : AbelStep) : Bool :=
  let w := v.base
  let H := PrimeMassA.primeRecipCap v.m v.P
  let N := PrimeMassA.primeCard v.m v.P
  decide (amplitude r e*(r.tau*hi)*
    (1/w.gram+c*((w.R:ℚ)^2*w.ratio)^2/(4*r.delta*(1-r.delta)*w.gram^2)) +
    (r.tau*hi)*v.discount r e*((16/77)*H+2311*(N:ℚ)*w.ratio/(1-r.delta)) ≤ e.height)

def ResidualQuote.check (v : ResidualQuote) (c : ℚ) (r : BandRow) (hi : ℚ)
    (e : AbelStep) : Bool :=
  geometryCheck r hi e && v.base.gramCheckAt c && v.base.radiusCheck r e &&
    v.markCheck r e && v.base.widthCheck r e && v.budgetCheck c r hi e

inductive ResidualTree
  | leaf (v : ResidualQuote)
  | split (left right : ResidualTree)
  deriving Repr

def ResidualTree.check : ResidualTree → ℚ → BandRow → ℚ → AbelStep → Bool
  | .leaf v, c, r, hi, e => v.check c r hi e
  | .split l h, c, r, hi, e =>
    let m := (r.lo+hi)/2
    l.check c (restrictWindow r r.lo m) m e && h.check c (restrictWindow r m hi) hi e

def ResidualTree.atIndex (t : ResidualTree) (c : ℚ) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some code,some hi => t.check c (frozenRow i).band hi (rowStep i code)
  | _,_ => false

end LegendreP2.Proofs.K2.MomentSquareA

-- ==== from H25A FutureSquare38Part07.lean lines 747-954 ====

namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The moment bound is the only analytic input that depends on the tariff coefficient. -/
def MomentInput (c : ℚ) : Prop :=
  ∀ R : ℕ, momentMin c ≤ R → R ≤ 104060400 →
    let S := gramSupport (R:ℝ) R
    (LegendreP2.Skeleton.gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ)*|lcmCoeff S (selbergCoeff S) m|) ≤ (c:ℝ)*(R:ℝ)^4

private theorem Quote.payChecks (w : Quote) {r : BandRow} {e : AbelStep} {hi c : ℚ}
    (hh : r.hi = some hi) (hcost : 0 ≤ c) (geo : geometryCheck r hi e = true)
    (hRadius : 1 < w.R) (mPos : 0 < w.cube) (cube : w.cube^3 ≤ w.R) (gPos : 0 < w.gram)
    (lowExp : (expPoint 16 w.logLo).hi ≤ (w.R:ℚ))
    (topExp : (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo)
    (gMin : w.gram ≤ w.logLo + 333/250 - 12/(w.cube:ℚ))
    (radius : w.radiusCheck r e = true) (mark : w.markCheck r e = true)
    (width : w.widthCheck r e = true)
    (budget : amplitude r e*(r.tau*hi)*
      (1/w.gram + c*((w.R:ℚ)^2*w.ratio)^2/(4*r.delta*(1-r.delta)*w.gram^2)) ≤ e.height)
    (moment : let S := gramSupport (w.R:ℝ) w.R
      (LegendreP2.Skeleton.gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ)*|lcmCoeff S (selbergCoeff S) m|) ≤ (c:ℝ)*(w.R:ℝ)^4)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  simp only [Quote.radiusCheck,decide_eq_true_eq] at radius
  simp only [Quote.markCheck,decide_eq_true_eq,mul_right_comm r.tau r.lo r.a] at mark
  obtain ⟨zPos,rhoPos,frac,etaPos,fit,_,leftSide,rightSide⟩ := mark
  simp only [Quote.widthCheck,decide_eq_true_eq] at width
  have r1 : 1 < (w.R:ℝ) := by exact_mod_cast hRadius
  have rp : 0 < (w.R:ℝ) := zero_lt_one.trans r1
  have gpositive : 0 < (w.gram:ℝ) := Rat.cast_pos.mpr gPos
  have ellmin : 0 < (r.tau:ℝ)*r.lo := mul_pos (Rat.cast_pos.mpr ht) (Rat.cast_pos.mpr hl)
  have lowE := (expPoint_sound 16 w.logLo).2.trans ((Rat.cast_le (K := ℝ)).mpr lowExp)
  have highE := ((Rat.cast_le (K := ℝ)).mpr topExp).trans (expPoint_sound 16 w.logHi).1
  push_cast at lowE highE
  have logLo : (w.logLo:ℝ) ≤ Real.log w.R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) lowE
  have logHi : Real.log w.R ≤ (w.logHi:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log rp highE
  have gmin' := (Rat.cast_le (K := ℝ)).mpr gMin
  push_cast at gmin'
  have gramLo : (w.gram:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (w.R:ℝ) w.R) := by
    apply lowerGram (m := (w.cube:ℝ)) (b := (w.logLo:ℝ)) r1 (by exact_mod_cast mPos)
      (by exact_mod_cast cube) logLo
    rw [show (1.332:ℝ) = 333/250 by norm_num]
    exact gmin'
  have zPos' := (Rat.cast_lt (K := ℝ)).mpr zPos
  have rhoPos' := (Rat.cast_le (K := ℝ)).mpr rhoPos
  have frac' := (Rat.cast_le (K := ℝ)).mpr frac
  have fit' := (Rat.cast_le (K := ℝ)).mpr fit
  have left' := (Rat.cast_le (K := ℝ)).mpr leftSide
  have right' := (Rat.cast_le (K := ℝ)).mpr rightSide
  have budget' := (Rat.cast_le (K := ℝ)).mpr budget
  push_cast at zPos' rhoPos' frac' fit' left' right' budget'
  have curEq : ((curvature r:ℚ):ℝ) = (r.curve:ℝ)*9*((r.U:ℝ)-1/3) := by
    unfold curvature
    push_cast <;> rfl
  rw [curEq] at fit'
  have Kpos : 0 ≤ (amplitude r e:ℝ) := (Rat.cast_pos.mpr hamp).le
  have dpos : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by
    constructor
    · exact Rat.cast_pos.mpr hd
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K := ℝ)).mpr hd')
  intro q hp hlow
  have mem : InCell r n e q := ⟨hp,hlow⟩
  obtain ⟨hz,hy⟩ := domain q mem
  have dom := MomentDomainA.verify (R := (w.R:ℚ)) (Q := w.ratio) hh hn hc mem hl ht
    ha he0 he1 hx hcur (Nat.cast_nonneg _) width.1.le radius.1 radius.2 width.2
  have zero (p : ℕ) (h : p ∈ pairSupport (r.kernel n) (gramSupport (w.R:ℝ) w.R) q) :
      pairCoeff (r.kernel n) (gramSupport (w.R:ℝ) w.R) (amplitude r e:ℝ) p = 0 := by
    have hpbase := dom.prime_floor p (by simpa only [Rat.cast_natCast] using h)
    have hhlog := dom.prime_log_lo p (by simpa only [Rat.cast_natCast] using h)
    have hw := dom.prime_weight p (by simpa only [Rat.cast_natCast] using h)
    apply pair_zero r1 h logHi gramLo gpositive zPos' hpbase rhoPos' frac' ellmin hhlog
      (Rat.cast_nonneg.mpr etaPos) Kpos hw fit'
    · rw [show (1.48:ℝ) = 37/25 by norm_num]
      exact sub_nonneg.mpr left'
    · rw [show (1.48:ℝ) = 37/25 by norm_num]
      exact sub_nonneg.mpr right'
  have prime := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp)
  apply paidFixedAt r e n q (w.R:ℝ) (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ)
    ((r.tau:ℝ)*hi) c (Rat.cast_nonneg.mpr hcost) hn prime hk hz hy dpos r1 (by simpa only [Rat.cast_natCast] using dom.cut)
    dom.amp Kpos gpositive gramLo dom.ell_pos dom.ell_hi dom.quotient zero
  · exact moment
  · exact budget'

/-- An accepted integer radius pays the indicated cell throughout the window. -/
theorem Quote.sound (w : Quote) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (check : w.check r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  simp only [Quote.check,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,mark⟩,width⟩,budget⟩ := check
  simp only [Quote.gramCheck,decide_eq_true_eq] at gr
  obtain ⟨rMin,rMax,mPos,cube,gPos,_,_,lowExp,topExp,gMin⟩ := gr
  apply w.payChecks (c := 3/10) hh (by norm_num) geo (by omega) mPos cube gPos
    lowExp topExp gMin radius mark width (of_decide_eq_true budget) ?_ n hn hc hk domain
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    FiniteMomentA.moment_cap w.R (w.R:ℝ) (by omega) rMax

/-- The same window proof with a supplied uniform first-moment tariff. -/
theorem Quote.soundAt (w : Quote) (c : ℚ) (hcost : 0 ≤ c) (hmom : MomentInput c) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (check : w.checkAt c r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  simp only [Quote.checkAt,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,mark⟩,width⟩,budget⟩ := check
  simp only [Quote.gramCheckAt,decide_eq_true_eq] at gr
  obtain ⟨rMin,rMax,mPos,cube,gPos,_,_,lowExp,topExp,gMin⟩ := gr
  have small := momentMin_gt_one c
  apply w.payChecks (c := c) hh hcost geo (by omega) mPos cube gPos
    lowExp topExp gMin radius mark width (of_decide_eq_true budget) ?_ n hn hc hk domain
  exact hmom w.R rMin rMax

theorem Tree.sound (t : Tree) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : t.check r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf w => exact w.sound hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

theorem Tree.paid (t : Tree) (i : Fin 38) (j : ℕ) (ok : t.atIndex i j = true) : PaidIndex i j := by
  apply paidIndex_intro
  unfold atIndex at ok
  cases hc : (packedRow i).codes[j]? with
  | none => simp [hc] at ok
  | some c =>
    cases hb : (frozenRow i).band.hi with
    | none => simp [hc,hb] at ok
    | some b =>
      refine ⟨c,rfl,?_⟩
      intro n hn hL
      have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
      have hk := (G21.band_geometry _ n hn hL tab.1 (verifiedDegree _ _ tab.2.1)).1
      apply t.sound hb (by simpa [hc,hb] using ok) n hn hL hk
      intro q h
      exact cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? hc) hk h.1 h.2

theorem Tree.soundAt (t : Tree) (cst : ℚ) (hcost : 0 ≤ cst) (hmom : MomentInput cst) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : t.checkAt cst r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf w => exact w.soundAt cst hcost hmom hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [checkAt,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

theorem Tree.paidAt (t : Tree) (cst : ℚ) (hcost : 0 ≤ cst) (hmom : MomentInput cst) (i : Fin 38) (j : ℕ) (ok : t.atIndexAt cst i j = true) : PaidIndex i j := by
  apply paidIndex_intro
  unfold atIndexAt at ok
  cases hc : (packedRow i).codes[j]? with
  | none => simp [hc] at ok
  | some c =>
    cases hb : (frozenRow i).band.hi with
    | none => simp [hc,hb] at ok
    | some b =>
      refine ⟨c,rfl,?_⟩
      intro n hn hL
      have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
      have hk := (G21.band_geometry _ n hn hL tab.1 (verifiedDegree _ _ tab.2.1)).1
      apply t.soundAt cst hcost hmom hb (by simpa [hc,hb] using ok) n hn hL hk
      intro q h
      exact cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? hc) hk h.1 h.2

end LegendreP2.Proofs.K2.MomentSquareA

namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton
theorem quarterMoment : MomentInput (1/4) := by
  intro R hlo hhi
  norm_num [momentMin] at hlo
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    FiniteMomentA.moment_cap_quarter R (R:ℝ) hlo hhi

theorem tightMoment : MomentInput (28/125) := by
  intro R hlo hhi
  simp only [momentMin,if_pos rfl] at hlo
  simpa only [Rat.cast_div,Rat.cast_ofNat,show (224/1000:ℝ) = 28/125 by norm_num] using
    FiniteMomentA.moment_cap_224 R (R:ℝ) hlo hhi
end LegendreP2.Proofs.K2.MomentSquareA


-- ==== from H25A FutureSquare30Part05.lean lines 146-478 ====
namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 Finset
open LegendreP2.Proofs.G23
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Reindex a sifted quotient back to the original integer window. -/
private theorem weightedQuotient (r : BandRow) (n d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    weightedTotal n r.delta (fun m => if d ∣ m then f (m/d) else 0) =
      quotientMass r n d f := by
  classical
  unfold weightedTotal quotientMass
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun m _ => m/d) (fun v _ => v*d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hw,hdv⟩ := mem_filter.mp hm
    apply (quotient_mem_iff n d _ hd).mpr
    rwa [Nat.div_mul_cancel hdv]
  · intro v hv
    exact mem_filter.mpr ⟨(quotient_mem_iff n d v hd).mp hv,dvd_mul_left d v⟩
  · intro m hm
    exact Nat.div_mul_cancel (mem_filter.mp hm).2
  · intro v _
    exact Nat.mul_div_cancel v hd
  · intro m hm
    rw [Nat.div_mul_cancel (mem_filter.mp hm).2]

private theorem roughPrefix (r : BandRow) (n d q : ℕ) (hd : 0 < d) (bound : 127 < q) :
    quotientMass r n d (fun v => siftIndicator v q) ≤
      divSiftMass n r.delta Prefix.table127.primes d := by
  classical
  rw [← weightedQuotient r n d hd]
  unfold divSiftMass weightedTotal
  apply sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
  have mp : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
  change (if d ∣ m then siftIndicator (m/d) q else 0) ≤
    (if divSiftOK Prefix.table127.primes d m then (1:ℝ) else 0)
  by_cases dv : d ∣ m
  · rw [ite_eq_left dv]
    by_cases rough : ∀ p ∈ (m/d).primeFactors, (q:ℝ) ≤ (p:ℝ)
    · have sift : divSiftOK Prefix.table127.primes d m := by
        refine ⟨dv,?_⟩
        intro p hp hdiv
        obtain ⟨hprime,hle⟩ := Prefix.table127.factors p hp
        have hle' : p ≤ 127 := hle
        have hm' := rough p (hprime.mem_primeFactors hdiv (Nat.div_pos (Nat.le_of_dvd mp dv) hd).ne')
        exact (Nat.not_le_of_gt (hle'.trans_lt bound)) (by exact_mod_cast hm')
      simp only [siftIndicator,ite_eq_left rough,ite_eq_left sift,le_refl]
    · simp only [siftIndicator,ite_eq_right rough]
      split <;> norm_num
  · have miss : ¬divSiftOK Prefix.table127.primes d m := fun hh => dv hh.1
    simp [dv,miss]

private theorem table127Charge :
    (Prefix.table127.entries 420).hi*500 ≤ 57*Prefix.sieveScale := by decide +kernel

/-- Fixed prime prefix for the small residual cofactors. Its capacity uses
the upper endpoint P and the actual quotient ratio, uniformly in p. -/
theorem prefix127Mass (r : BandRow) (n p q P : ℕ) (Q : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hq : 127 < q) (hlt : p < P)
    (hd : 1/5 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (hQ : (q:ℝ)/(2*n) ≤ Q)
    (cap : (17/16:ℝ)^420*(P:ℝ)*Q ≤ 32*(1-r.delta)) :
    quotientMass r n (p*q) (fun v => siftIndicator v q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q)*((57/500)/(p:ℝ)+0) := by
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have qn := (div_le_iff₀ (by positivity): (q:ℝ)/(2*n) ≤ Q ↔ _).mp hQ
  have scaled : (17/16:ℝ)^420*((p*q:ℕ):ℝ) ≤ ((1-(r.delta:ℝ))*(2*n))*32 := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (17/16:ℝ)^420*((P:ℝ)*(Q*(2*n))) := mul_le_mul_of_nonneg_left
        (mul_le_mul (Nat.cast_le.mpr hlt.le) qn qpos.le (Nat.cast_nonneg _)) (by positivity)
      _ = ((17/16:ℝ)^420*(P:ℝ)*Q)*(2*n) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right cap (by positivity)).trans_eq (by ring)
  have score := Prefix.prefixMassUpper Prefix.table127 n (p*q) 420 r.delta hn
    (Nat.mul_pos hp (by omega)) hd (by decide) scaled
  have rate : ((Prefix.table127.entries 420).hi:ℝ)/Prefix.sieveScale ≤ 57/500 := by
    apply (div_le_div_iff₀ (by norm_num [Prefix.sieveScale]) (by norm_num)).mpr
    exact_mod_cast table127Charge
  have xpos : 0 ≤ (1-(r.delta:ℝ))*(2*n)/((p*q:ℕ):ℝ) :=
    div_nonneg (mul_nonneg (by linarith only [hd.2]) (by positivity)) (Nat.cast_nonneg _)
  calc
    _ ≤ _ := roughPrefix r n (p*q) q (Nat.mul_pos hp (by omega)) hq
    _ ≤ _ := score
    _ = ((1-(r.delta:ℝ))*(2*n)/(p*q:ℕ))*(((Prefix.table127.entries 420).hi:ℝ)/Prefix.sieveScale) := by ring
    _ ≤ ((1-(r.delta:ℝ))*(2*n)/(p*q:ℕ))*(57/500) := mul_le_mul_of_nonneg_left rate xpos
    _ = _ := by push_cast; field_simp [ppos.ne',qpos.ne']; ring

#print axioms prefix127Mass
end
end LegendreP2.Proofs.K2.MomentSquareA

namespace LegendreP2.Proofs.K2.GramBandA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton

abbrev cost := LowMomentA.cost

def bonus (R : ℕ) : ℚ :=
  if 100000 ≤ R then 131/100 else if 20000 ≤ R then 13/10
  else if 10000 ≤ R then 129/100 else 51/40

theorem cost_nonneg (R : ℕ) : 0 ≤ cost R := by
  unfold cost LowMomentA.cost
  repeat' split <;> norm_num

theorem gramBound (R : ℕ) (h : 5000 ≤ R) :
    Real.log R + (bonus R:ℝ) ≤ gram (gramSupport (R:ℝ) R) := by
  unfold bonus
  split
  next h1 =>
    have e := GramFloorA.strong R (by exact_mod_cast h1)
    norm_num at e ⊢
    exact e
  next =>
    split
    next h2 =>
      have e := GramFloorA.twenty R (by exact_mod_cast h2)
      norm_num at e ⊢
      exact e
    next =>
      split
      next h3 =>
        have e := GramFloorA.ten R (by exact_mod_cast h3)
        norm_num at e ⊢
        exact e
      next =>
        have e := GramFloorA.five R (by exact_mod_cast h)
        norm_num at e ⊢
        exact e

end LegendreP2.Proofs.K2.GramBandA

namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Quote.strongGramCheck (w : Quote) : Bool :=
  decide (5000 ≤ w.R ∧ w.R ≤ 104060400 ∧ 0 < w.cube ∧ w.cube^3 ≤ w.R ∧
    0 < w.gram ∧ 0 ≤ w.logLo ∧ w.logLo ≤ w.logHi ∧
    (expPoint 16 w.logLo).hi ≤ (w.R:ℚ) ∧ (w.R:ℚ) ≤ (expPoint 16 w.logHi).lo ∧
    w.gram ≤ w.logLo + GramBandA.bonus w.R)

def ResidualQuote.strongCheck (v : ResidualQuote) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && v.base.strongGramCheck && v.base.radiusCheck r e &&
    v.markCheck r e && v.base.widthCheck r e && v.budgetCheck (GramBandA.cost v.base.R) r hi e

def ResidualTree.strongCheck : ResidualTree → BandRow → ℚ → AbelStep → Bool
  | .leaf v, r, hi, e => v.strongCheck r hi e
  | .split l h, r, hi, e =>
    let m := (r.lo+hi)/2
    l.strongCheck (restrictWindow r r.lo m) m e && h.strongCheck (restrictWindow r m hi) hi e

def ResidualTree.strongAt (t : ResidualTree) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some code,some hi => t.strongCheck (frozenRow i).band hi (rowStep i code)
  | _,_ => false

private theorem Quote.strongGram (w : Quote) (h : w.strongGramCheck = true) :
    5000 ≤ w.R ∧ w.R ≤ 104060400 ∧ 1 < (w.R:ℝ) ∧ 0 < (w.gram:ℝ) ∧
    Real.log w.R ≤ (w.logHi:ℝ) ∧ (w.gram:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (w.R:ℝ) w.R) := by
  simp only [Quote.strongGramCheck,decide_eq_true_eq] at h
  obtain ⟨rMin,rMax,mPos,cube,gPos,_,_,lowExp,topExp,gMin⟩ := h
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
  exact gm.trans ((add_le_add bl le_rfl).trans (GramBandA.gramBound w.R rMin))

/-- Pay the residual on the explicit interval of small primes and prove
the coefficient vanishes on every remaining supported prime. -/
theorem ResidualQuote.strongSound (v : ResidualQuote)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : v.strongCheck r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  let w := v.base
  let c := GramBandA.cost w.R
  have hcost : 0 ≤ c := GramBandA.cost_nonneg w.R
  simp only [ResidualQuote.strongCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨geo,gr⟩,radius⟩,mark⟩,width⟩,budget⟩ := ok
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  obtain ⟨rMin,rMax,r1,gpos,logHi,gramLo⟩ := w.strongGram gr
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
  · exact LowMomentA.strongMoment w.R w.R (by omega) rMax
  · exact budget'

theorem ResidualTree.strongSound (t : ResidualTree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : t.strongCheck r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf v => exact v.strongSound hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [strongCheck,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

theorem ResidualTree.strongPaid (t : ResidualTree)
    (i : Fin 38) (j : ℕ) (ok : t.strongAt i j = true) : PaidIndex i j := by
  apply paidIndex_intro
  unfold strongAt at ok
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
      apply t.strongSound hb (by simpa [hx,hb] using ok) n hn hL hk
      intro q h
      exact cell_outer_domain _ _ n q code (frozen_check i) (List.mem_of_getElem? hx) hk h.1 h.2

#print axioms ResidualTree.strongPaid
end LegendreP2.Proofs.K2.MomentSquareA

-- ==== from H25A FutureSquare38Part06.lean lines 1001-1243 ====

namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Quote.residualGram (w : Quote) (c : ℚ) (h : w.gramCheckAt c = true) :
    momentMin c ≤ w.R ∧ w.R ≤ 104060400 ∧ 1 < (w.R:ℝ) ∧ 0 < (w.gram:ℝ) ∧
    Real.log w.R ≤ (w.logHi:ℝ) ∧ (w.gram:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (w.R:ℝ) w.R) := by
  simp only [Quote.gramCheckAt,decide_eq_true_eq] at h
  obtain ⟨rMin,rMax,mPos,cube,gPos,_,_,lowExp,topExp,gMin⟩ := h
  have small := momentMin_gt_one c
  have r1 : 1 < (w.R:ℝ) := by exact_mod_cast small.trans_le rMin
  have rp : 0 < (w.R:ℝ) := zero_lt_one.trans r1
  have lowE := (expPoint_sound 16 w.logLo).2.trans ((Rat.cast_le (K := ℝ)).mpr lowExp)
  have highE := ((Rat.cast_le (K := ℝ)).mpr topExp).trans (expPoint_sound 16 w.logHi).1
  push_cast at lowE highE
  have bl : (w.logLo:ℝ) ≤ Real.log w.R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) lowE
  have bh : Real.log w.R ≤ (w.logHi:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log rp highE
  refine ⟨rMin,rMax,r1,Rat.cast_pos.mpr gPos,bh,?_⟩
  apply lowerGram (m := (w.cube:ℝ)) (b := (w.logLo:ℝ)) r1 (by exact_mod_cast mPos)
    (by exact_mod_cast cube) bl
  have gm := (Rat.cast_le (K := ℝ)).mpr gMin
  push_cast at gm
  rw [show (1.332:ℝ) = 333/250 by norm_num]
  exact gm

/-- Geometric part common to all small-prime mass tariffs. -/
def ResidualQuote.blockCheck (v : ResidualQuote) (c : ℚ) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && v.base.gramCheckAt c && v.base.radiusCheck r e &&
    v.markCheck r e && v.base.widthCheck r e

private theorem ResidualQuote.soundUsing (v : ResidualQuote) (c : ℚ) (hmom : MomentInput c)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : v.blockCheck c r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y)
    (close : ∀ q, InCell r n e q → q.Prime → 11 < q →
      (r.kernel n).z ≤ q → (q:ℝ) < (r.kernel n).y →
      (0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) → 1 < (v.base.R:ℝ) →
      MomentDomainA.Domain r e hi (v.base.R:ℚ) v.base.ratio n q →
      0 ≤ (amplitude r e:ℝ) → 0 < (v.base.gram:ℝ) →
      (v.base.gram:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (v.base.R:ℝ) v.base.R) →
      0 ≤ (v.discount r e:ℝ) →
      (∀ p ∈ pairSupport (r.kernel n) (gramSupport (v.base.R:ℝ) v.base.R) q,
        p < v.P → v.m ≤ p ∧ pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) v.base.R)
        (amplitude r e:ℝ) p ≤ (v.discount r e:ℝ)) →
      (∀ p ∈ pairSupport (r.kernel n) (gramSupport (v.base.R:ℝ) v.base.R) q,
        v.P ≤ p → pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) v.base.R) (amplitude r e:ℝ) p = 0) →
      v.P ≤ 2000 →
      (let S := gramSupport (v.base.R:ℝ) v.base.R
       (LegendreP2.Skeleton.gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ)*|lcmCoeff S (selbergCoeff S) m|) ≤
          (c:ℝ)*(v.base.R:ℝ)^4) →
      outerCharge r n q ≤ r.unitMass n*e.height/q) :
    singletonPaid r n e := by
  classical
  let w := v.base
  simp only [ResidualQuote.blockCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨geo,gr⟩,radius⟩,mark⟩,width⟩ := ok
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  obtain ⟨rMin,rMax,r1,gpos,logHi,gramLo⟩ := w.residualGram c gr
  simp only [Quote.radiusCheck,decide_eq_true_eq] at radius
  simp only [Quote.widthCheck,decide_eq_true_eq] at width
  simp only [ResidualQuote.markCheck,decide_eq_true_eq,mul_right_comm r.tau r.lo r.a] at mark
  obtain ⟨zPos,rhoPos,frac,etaPos,fit,_,mLo,_,pPos,pMax,logPHi0,PLo,PHi,eps0,leftZ,leftP,rightHi⟩ := mark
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
  push_cast at zPos' rhoPos' frac' mLo' fit' lz lp rh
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
  exact close q mem prime exterior hz hy dpos r1 dom K0 gpos gramLo d0 small large pMax (hmom w.R rMin rMax)

/-- Pay the residual on the explicit interval of small primes and prove
the coefficient vanishes on every remaining supported prime. -/
theorem ResidualQuote.sound (v : ResidualQuote) (c : ℚ) (hcost : 0 ≤ c) (hmom : MomentInput c)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (ok : v.check c r hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  classical
  let w := v.base
  change (v.blockCheck c r hi e && v.budgetCheck c r hi e) = true at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨checked,fee⟩ := ok
  simp only [ResidualQuote.budgetCheck,decide_eq_true_eq] at fee
  have budget' := (Rat.cast_le (K := ℝ)).mpr fee
  push_cast at budget'
  apply v.soundUsing c hmom hh checked n hn hc hk domain
  intro q mem prime exterior hz hy dpos r1 dom K0 gpos gramLo d0 small large pMax mom
  apply paidFixedPairs r e n q v.m v.P (w.R:ℝ) (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ)
    ((r.tau:ℝ)*hi) c (v.discount r e:ℝ) (PrimeMassA.primeRecipCap v.m v.P:ℚ)
    (PrimeMassA.primeCard v.m v.P:ℕ) (Rat.cast_nonneg.mpr hcost) hn prime exterior hk hz hy dpos r1
    (by simpa only [Rat.cast_natCast] using dom.cut) dom.amp K0 gpos gramLo
    dom.ell_pos dom.ell_hi dom.quotient d0 small large
  · exact PrimeMassA.recip_le v.m v.P pMax
  · exact_mod_cast PrimeMassA.card_le v.m v.P pMax
  · exact mom
  · exact budget'

theorem ResidualQuote.soundBlock (v : ResidualQuote) (c : ℚ) (hcost : 0 ≤ c) (hmom : MomentInput c)
    {r : BandRow} {e : AbelStep} {hi : ℚ} (hh : r.hi = some hi) (checked : v.blockCheck c r hi e = true)
    (F T : ℚ) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (pay : amplitude r e*(r.tau*hi)*
      (1/v.base.gram+c*((v.base.R:ℚ)^2*v.base.ratio)^2/(4*r.delta*(1-r.delta)*v.base.gram^2)) +
      (r.tau*hi)*v.discount r e*(F*PrimeMassA.primeRecipCap v.m v.P +
        (PrimeMassA.primeCard v.m v.P:ℚ)*T) ≤ e.height)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y)
    (unit : ∀ q, InCell r n e q → 11 < q →
      ∀ p ∈ pairSupport (r.kernel n) (gramSupport (v.base.R:ℝ) v.base.R) q, p < v.P →
        quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
          ((1-(r.delta:ℝ))*(2*n)/q)*((F:ℝ)/(p:ℝ)+(T:ℝ))) :
    singletonPaid r n e := by
  classical
  let w := v.base
  have budget' := (Rat.cast_le (K := ℝ)).mpr pay
  push_cast at budget'
  apply v.soundUsing c hmom hh checked n hn hc hk domain
  intro q mem prime exterior hz hy dpos r1 dom K0 gpos gramLo d0 small large pMax mom
  apply paidFixedPairsWith r e n q v.m v.P (w.R:ℝ) (amplitude r e:ℝ) (w.gram:ℝ) (w.ratio:ℝ)
    ((r.tau:ℝ)*hi) c (v.discount r e:ℝ) (PrimeMassA.primeRecipCap v.m v.P:ℚ)
    (PrimeMassA.primeCard v.m v.P:ℕ) F T (Rat.cast_nonneg.mpr hcost) hn prime exterior hk hz hy dpos r1
    (by simpa only [Rat.cast_natCast] using dom.cut) dom.amp K0 gpos gramLo
    dom.ell_pos dom.ell_hi dom.quotient d0 (Rat.cast_nonneg.mpr hF) (Rat.cast_nonneg.mpr hT) (unit q mem exterior) small large
  · exact PrimeMassA.recip_le v.m v.P pMax
  · exact_mod_cast PrimeMassA.card_le v.m v.P pMax
  · exact mom
  · exact budget'

theorem ResidualTree.sound (t : ResidualTree) (cst : ℚ) (hcost : 0 ≤ cst) (hmom : MomentInput cst)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : t.check cst r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf v => exact v.sound cst hcost hmom hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

theorem ResidualTree.paid (t : ResidualTree) (c : ℚ) (hcost : 0 ≤ c) (hmom : MomentInput c)
    (i : Fin 38) (j : ℕ) (ok : t.atIndex c i j = true) : PaidIndex i j := by
  apply paidIndex_intro
  unfold atIndex at ok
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
      apply t.sound c hcost hmom hb (by simpa [hx,hb] using ok) n hn hL hk
      intro q h
      exact cell_outer_domain _ _ n q code (frozen_check i) (List.mem_of_getElem? hx) hk h.1 h.2

end LegendreP2.Proofs.K2.MomentSquareA
