import SmoothPrices.S8SignedRange
import MovingMixedCell

namespace ClosedCusp.SignedRangeCell
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval
open G25 H25 K2.PhaseSquareA Finset MovingRadius MovingMix
set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option Elab.async false

abbrev SmallTest := SecondaryGram.Quote → ℕ → ℕ → Bool
def Proves (test : SmallTest) : Prop :=
  ∀ {s : SecondaryGram.Quote} {limit k : ℕ}, test s limit k=true →
    2 ≤ s.radius ∧ s.cut ≤ limit ∧ 0<s.floor ∧ (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut)

def topCap (v : MovingRadius.Cert) (r : BandRow) (e : AbelStep) : ℚ :=
  slope1 r e+max 0 (scaleHi v)/ell0 r

def primeCap (w : MovingMix.Cert) (r : BandRow) (e : AbelStep) : ℚ :=
  if w.cut=0 then topCap w.moving r e else w.cutHi/ell0 r

def lineA (w : MovingMix.Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : ℚ :=
  let c:=r.a+(beta w-37/25)/ell0 r
  let u:=signedRate w r e
  1-ratio w.moving+ratio w.moving*(min (c/gramRate w r H e) (c/u)-r.a/u)

theorem signs {r : BandRow} {n q R C D Dcut : ℕ} {E E0 rho g gl beta base : ℝ}
    {A B α lo hi K : ℚ} (eqE : (r.tau:ℝ)*logX n=E) (ep : 0 < E0) (e : E0 ≤ E)
    (gp : 0 < g) (hr : 1 < (R:ℝ)) (hp : 0 < Real.log R+beta)
    (gram : Real.log R+beta ≤ gram (gramSupport (R:ℝ) C)) (upper : Real.log R+beta ≤ g*E)
    (top : Real.log C ≤ (hi:ℝ)*E) (start : (lo:ℝ) ≤ r.a) (bp : 1 < base)
    (below : base ≤ (r.kernel n).z) (small : (Dcut:ℝ) ≤ base) (alpha : (α:ℝ) ≤ 1)
    (rhoOne : 1 ≤ rho) (frac : base ≤ rho*(base-1)) (bd : beta ≤ 1.48)
    (lp : 0<gl) (lower : gl*E ≤ Real.log R+beta)
    (ca : (A:ℝ) ≤ 1-rho+rho*(min (((lo:ℝ)+(beta-1.48)/E0)/gl) (((lo:ℝ)+(beta-1.48)/E0)/g)-(lo:ℝ)/g)) (cb : (B:ℝ) ≤ rho/g)
    (sign : BernsteinPanels.check (α+(1-α)*A) ((1-α)*B) 1 (curvature r) r.V K 13 lo hi=true) :
    ∀ p∈pairSupport (r.kernel n) (gramSupport (R:ℝ) C) q,
      (r.kernel n).w p ≤ K*(1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (D:ℝ) Dcut) α p)^2 := by
  intro p member
  obtain ⟨inS,prime,zp,_⟩ := mem_filter.mp member
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr prime.pos
  have epos:=lt_of_lt_of_le ep e
  have pl:=below.trans zp
  have pc : (p:ℝ) < C := (mem_filter.mp inS).2.2.2 p (Nat.mem_primeFactors.mpr ⟨prime,dvd_rfl,prime.ne_zero⟩)
  have pR : (p:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp inS).1)
  have logbound := Real.log_le_log ppos pc.le
  have logR := Real.log_le_log ppos pR.le
  have lognon := Real.log_nonneg (bp.trans_le pl).le
  obtain ⟨lin,coeff⟩ := S9OpenRates.restrictedFacts member epos eqE.ge rfl hr hp gram le_rfl bp pl rhoOne frac
  have curv : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/E)^2 := by
    change min _ (min _ _) ≤ _
    apply (min_le_right _ _).trans
    apply (min_le_right _ _).trans
    change (r.curve:ℝ)*9*((r.U:ℝ)-1/3)*(Real.log p/Real.log (Real.exp ((r.tau:ℝ)*logX n)))^2 ≤ _
    simp [curvature,Real.log_exp,eqE]
  have low : (lo:ℝ) ≤ Real.log p/E := by
    apply (le_div_iff₀ epos).mpr
    have hz : r.cut n r.a ≤ (p:ℝ) := zp
    rw [cut_exponential,eqE] at hz
    have zlog := (Real.le_log_iff_exp_le ppos).mpr hz
    nlinarith only [mul_le_mul_of_nonneg_right start epos.le,zlog]
  have high := (div_le_iff₀ epos).mpr (logbound.trans top)
  have singleton : 1-rho+rho*((Real.log p+beta-1.48)/(Real.log R+beta)) ≤ 
      1+selbergCoeff (gramSupport (R:ℝ) C) p := by
    convert coeff using 1 <;> field_simp [hp.ne'] <;> ring
  have cf := SignedRange.affine ep e lp lower upper bd (by linarith : 0 ≤ rho) lognon low ca cb singleton
  have away : p∉gramSupport (D:ℝ) Dcut := MovingMix.outsideCut prime (small.trans pl)
  have tilted : ((α+(1-α)*A:ℚ):ℝ) + (((1-α)*B:ℚ):ℝ)*(Real.log p/E) ≤ 
      1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (D:ℝ) Dcut) α p := by
    rw [S8Mixed.singleton]
    simp only [S8Mixed.supported,if_neg away,add_zero,mul_one]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left cf (sub_nonneg.mpr alpha)]
  exact BernsteinPanels.sound (w:=(r.kernel n).w p) (s:=1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (D:ℝ) Dcut) α p)
    13 sign low high (by simpa using lin) (by simpa using curv) tilted

theorem newCutBound (pe : LegendreInputs.PrimeEstimates) (w : MovingMix.Cert) (r : BandRow) (H : ℚ) (e : AbelStep)
    (R : ℕ) (current : ℝ) (left : 0 < (ell0 r:ℝ)) (low : (ell0 r:ℝ) ≤ current)
    (m500 : 500 ≤ w.moving.m) (small : w.small.radius ≤ w.moving.m) (mR : w.moving.m ≤ R)
    (logR : Real.log R ≤ (rawHi w.moving r H e:ℝ)) (topR : Real.log R ≤ (SignedRangeCell.topCap w.moving r e:ℝ)*current)
    (c : cutCheck w r H e=true) :
    let P:=if w.cut=0 then R else w.cut
    1 < P ∧ w.small.radius ≤ P ∧ Real.log R+(beta w:ℝ) ≤ gram (gramSupport (R:ℝ) P) ∧
      Real.log P ≤ (SignedRangeCell.primeCap w r e:ℝ)*current := by
  have full:=MovingGram.floor m500 mR
  by_cases h : w.cut=0
  · have zero : w.loss=0 := by simpa [cutCheck,h] using c
    simpa [h,beta,zero,SignedRangeCell.primeCap] using And.intro (show 1 < R by omega) (And.intro (small.trans mR) (And.intro full topR))
  · simp only [if_neg h]
    simp only [cutCheck,if_neg h,decide_eq_true_eq] at c
    obtain ⟨cp,sub,cm,seven,order,up0,loglo,loghi,loss⟩ := c
    have lb:=S8FastLog.lower_sound (by omega : 0 < w.cut) loglo
    have ub:=S8FastLog.upper_sound (by omega : 0 < w.cut) loghi
    have restricted:=restrictGram pe R w.cut w.cutLo (rawHi w.moving r H e) w.loss _ cp (cm.trans mR) seven order lb logR full loss
    refine ⟨cp,sub,?_,?_⟩
    · dsimp [beta];push_cast;linarith only [restricted]
    · rw [SignedRangeCell.primeCap,if_neg h,Rat.cast_div]
      calc _ ≤ (w.cutHi:ℝ) := ub
           _ = ((w.cutHi:ℝ)/(ell0 r:ℝ))*(ell0 r:ℝ) := (div_mul_cancel₀ _ left.ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_left low (div_nonneg (Rat.cast_nonneg.mpr up0) left.le)

def checkWith (test : SecondaryGram.Quote → ℕ → ℕ → Bool) (w : MovingMix.Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : Bool :=
  let v:=w.moving
  geometryCheck r H e && cutCheck w r H e && test w.small v.base w.walk &&
  decide (500 ≤ v.m ∧ 2 ≤ v.base ∧ 2 ≤ w.small.radius ∧ w.small.cut ≤ w.small.radius ∧
    w.small.cut ≤ v.base ∧ w.small.radius ≤ v.m ∧ 0 ≤ w.alpha ∧ w.alpha ≤ 1 ∧
    0 < slope0 r e ∧ 0 ≤ slope1 r e ∧ 0 ≤ r.a ∧ beta w ≤ 37/25 ∧
    0 ≤ r.a ∧ 0 < signedRate w r e ∧ 0 < gramRate w r H e ∧
    0 ≤ correction v r ∧ 0 ≤ crossCost w r ∧ SignedRangeCell.primeCap w r e ≤ e.lo ∧ 2*SignedRangeCell.primeCap w r e+e.hi ≤ 1 ∧
    charge w r H e ≤ e.height) &&
  decide ((v.m:ℚ) ≤ (expPoint 16 (rawLo v r e)).lo ∧
    (expPoint 16 (rawHi v r H e)).hi+1 ≤ (10000:ℚ)^(v.k+1) ∧
    (v.base:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo) &&
  BernsteinPanels.check (w.alpha+(1-w.alpha)*SignedRangeCell.lineA w r H e) ((1-w.alpha)*lineB w r e) 1
    (curvature r) r.V (amplitude r e) 13 r.a (SignedRangeCell.primeCap w r e)

theorem cellWith (test : SmallTest) (oracle : Proves test) (pe : LegendreInputs.PrimeEstimates) (w : MovingMix.Cert) (r : BandRow) (H : ℚ)
    (e : AbelStep) (hH : r.hi=some H) (ok : SignedRangeCell.checkWith test w r H e=true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) : singletonPaid r n e := by
  simp only [SignedRangeCell.checkWith,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨geo,cutCheck⟩,smallCheck⟩,cond⟩,exps⟩,panels⟩ := ok
  obtain ⟨m500,base2,d2,same,dBase,dm,a0,a1,sl0,sl1,sp,betamax,axis,gpos,gpRate,cp,tp0,cutQ,cutS,spent⟩ := cond
  obtain ⟨anchor,fits,zbase⟩ := exps
  obtain ⟨_,_,smallPos,smallGram⟩ := oracle smallCheck
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he,_,_,_,curv,kpos⟩ := geo
  let v:=w.moving
  change 500 ≤ v.m at m500
  change 2 ≤ v.base at base2
  intro q prime below
  let E := (r.tau:ℝ)*logX n
  let u := (q:ℝ)/(2*n)
  let R := radius (Real.exp (v.c:ℝ)) u
  let P := if w.cut=0 then R else w.cut
  have mem : InCell r n e q := ⟨prime,below⟩
  have primeq := Nat.prime_of_mem_primesBelow (show q∈Nat.primesBelow _ from prime)
  have tp : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr ht
  have e0 : 0 < (ell0 r:ℝ) := Rat.cast_pos.mpr (mul_pos ht hl)
  have eL : (ell0 r:ℝ) ≤ E := by simpa [ell0,E] using mul_le_mul_of_nonneg_left hc.1 tp.le
  have eH : E ≤ (ellH r H:ℝ) := by
    simpa [E,ellH] using mul_le_mul_of_nonneg_left (hc.2 H (by simp [hH])) tp.le
  have ep:=e0.trans_le eL
  obtain ⟨ql,qh⟩ := cellLogs r n q e mem
  have z : (scaleLo v:ℝ) ≤ (v.c:ℝ)+Real.log 2/2 ∧ (v.c:ℝ)+Real.log 2/2 ≤ (scaleHi v:ℝ) := by
    dsimp [scaleLo,scaleHi];push_cast;constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have p : 0 < ell0 r := mul_pos ht hl
  have startHi : slope1 r e ≤ SignedRangeCell.topCap v r e ∧ scaleHi v ≤ (SignedRangeCell.topCap v r e-slope1 r e)*ell0 r := by
    simp [SignedRangeCell.topCap,div_mul_cancel₀ _ p.ne',div_nonneg (le_max_left _ _) p.le]
  let safe:=slope1 r e+max 0 (scaleHi v+beta w)/ell0 r
  have startG : slope1 r e ≤ safe ∧ scaleHi v+beta w ≤ (safe-slope1 r e)*ell0 r := by
    simp [safe,v,div_mul_cancel₀ _ p.ne',div_nonneg (le_max_left _ _) p.le]
  obtain ⟨rm,logTop,topR,_,lowR⟩ :=
    window (c:=(v.c:ℝ)) (m:=v.m) (E:=E) (E0:=(ell0 r:ℝ)) (EH:=(ellH r H:ℝ))
      (tau:=(r.tau:ℝ)) (beta:=(beta w:ℝ)) (top:=(SignedRangeCell.topCap v r e:ℝ))
      (rlo:=(slope0 r e:ℝ)) (rhi:=(slope1 r e:ℝ)) (bonus:=(MovingMix.bonus w:ℝ))
      (g:=(safe:ℝ)) (tlog:=(rawHi v r H e:ℝ)) hn primeq.pos (by omega) tp e0 eL eH rfl ql qh
      (by simp [slope0,slope1]) z ⟨Rat.cast_nonneg.mpr sl0.le,Rat.cast_nonneg.mpr sl1⟩ (by simp [rawLo,v])
      (base_exp anchor) (by simp [rawHi]) (by exact_mod_cast startHi) (by exact_mod_cast startG) (by simp [MovingMix.bonus,v])
  have mr : v.m ≤ R := rm
  have up : 0 < u := div_pos (Nat.cast_pos.mpr primeq.pos) (mul_pos (by norm_num) (Nat.cast_pos.mpr hn))
  have anchor' : (v.m:ℝ) ≤ Real.exp (v.c:ℝ)/Real.sqrt u :=
    (Nat.cast_le.mpr mr).trans (Nat.floor_le (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))
  have tight := (radius_strip (c:=(v.c:ℝ)) (E:=E) (by omega : 2 ≤ v.m) hn primeq.pos tp rfl ql qh anchor').2
  have gR : Real.log (R:ℝ)+(beta w:ℝ) ≤ (signedRate w r e:ℝ)*E := by
    have sup := upperRateWindow (s:=(slope1 r e:ℝ)) (b:=(scaleHi v:ℝ)+(beta w:ℝ)) e0 eL eH
    have tight' : Real.log (R:ℝ) ≤ (slope1 r e:ℝ)*E+((v.c:ℝ)+Real.log 2/2) := by simpa [slope1,R,u] using tight
    have bound := (show Real.log (R:ℝ)+(beta w:ℝ) ≤ (slope1 r e:ℝ)*E+((scaleHi v:ℝ)+(beta w:ℝ)) by linarith only [tight',z.2]).trans sup
    simpa [signedRate,v,hH] using bound
  have large : 1 < R := by omega
  obtain ⟨cp2,subC,whole,topP⟩ := SignedRangeCell.newCutBound pe w r H e R E e0 eL m500 dm mr logTop topR cutCheck
  have pf : 1 < P := cp2
  have late : (gramRate w r H e:ℝ)*E ≤ Real.log R+(beta w:ℝ) := by
    apply le_trans _ lowR
    simpa only [gramRate,Rat.cast_add,Rat.cast_min,Rat.cast_div] using
      (rateWindow (b:=(MovingMix.bonus w:ℝ)) (s:=(slope0 r e:ℝ)) e0 eL eH)
  have rawPos : 0 < Real.log R+(beta w:ℝ) := (mul_pos (Rat.cast_pos.mpr gpRate) ep).trans_le late
  have xp := raw_upper v r H e R (by omega) logTop fits
  have ph := phase v.k (by omega : 1 ≤ v.m) mr xp
  have delta : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 :=
    ⟨Rat.cast_pos.mpr hd,by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hd')⟩
  have phpos : 0 ≤ (Q7.phaseConst v.k v.m:ℝ) := (show 0 ≤ (Q5.PhaseUniform.phaseCostU R:ℝ) by exact_mod_cast Q5.PhaseUniform.phaseCostU_nonneg R).trans ph
  have bz : (v.base:ℝ) ≤ (r.kernel n).z := by
    have raw:=base_exp zbase
    change (v.base:ℝ) ≤ r.cut n r.a
    rw [cut_exponential,mul_right_comm (r.tau:ℝ) (logX n) (r.a:ℝ)]
    push_cast at raw
    exact raw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1 (mul_nonneg tp.le (Rat.cast_nonneg.mpr ha))))
  have bp2 : (2:ℝ) ≤ v.base := by exact_mod_cast base2
  have bp : 0 < (v.base:ℝ)-1 := by linarith
  have fr : (ratio v:ℝ)=(v.base:ℝ)/(v.base-1) := by simp [ratio]
  obtain ⟨qz,qy⟩ := domain q mem
  have one : 0 < 1-(r.delta:ℝ) := by linarith only [delta.2]
  apply MovingMix.physicalAux pe r n q R P w.small.radius w.small.cut hn ⟨primeq,qz,qy⟩ hk delta large
    (by omega) (dm.trans mr) (same.trans subC) ⟨Nat.cast_pos.mpr (by omega),cutoff rfl ep.le (by omega) primeq.pos ql qh topP
      (by exact_mod_cast cutQ) (by exact_mod_cast cutS)⟩
    w.alpha (amplitude r e) E (ellH r H) ((gramRate w r H e:ℝ)*E) w.small.floor (Real.exp (v.c:ℝ))
    v.m (correction v r) (Q7.phaseConst v.k v.m) (1/(gramRate w r H e:ℝ)+(correction v r:ℝ)/((ell0 r:ℝ)*(gramRate w r H e:ℝ)^2))
    (crossCost w r) e.height (Rat.cast_nonneg.mpr a0) (by exact_mod_cast a1) (Rat.cast_nonneg.mpr kpos.le) (amp rfl ep ql he curv)
    ep eH rfl (mul_pos (Rat.cast_pos.mpr gpRate) ep) (late.trans whole) (Rat.cast_pos.mpr smallPos) smallGram
    (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr mr) (Real.exp_pos _).le rfl ph (Rat.cast_nonneg.mpr cp)
    (correction_ok v r delta.1 (by linarith only [delta.2]) phpos) (Rat.cast_nonneg.mpr tp0)
    (crossBound w r (by omega) (Rat.cast_nonneg.mpr a0) one) (normalized (Rat.cast_pos.mpr gpRate) e0 eL (Rat.cast_nonneg.mpr cp))
  · apply SignedRangeCell.signs (A:=SignedRangeCell.lineA w r H e) (B:=lineB w r e) (lo:=r.a) (hi:=SignedRangeCell.primeCap w r e) (base:=(v.base:ℝ)) (rho:=(ratio v:ℝ))
      rfl e0 eL (Rat.cast_pos.mpr gpos) (by exact_mod_cast large) rawPos whole gR topP le_rfl (by linarith) bz
      (Nat.cast_le.mpr dBase) (by exact_mod_cast a1)
    · rw [fr];exact (le_div_iff₀ bp).mpr (by linarith)
    · rw [fr,div_mul_cancel₀ _ bp.ne']
    · rw [show (1.48:ℝ)=37/25 by norm_num]
      simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr betamax)
    · exact Rat.cast_pos.mpr gpRate
    · exact late
    · rw [show (1.48:ℝ)=37/25 by norm_num];simp [SignedRangeCell.lineA,v]
    · simp [lineB,v]
    · exact panels
  · have h:=(Rat.cast_le (K:=ℝ)).mpr spent
    simpa [charge,v] using h

theorem jobWith (test : SmallTest) (oracle : Proves test) (pe : LegendreInputs.PrimeEstimates) (w : MovingMix.Cert) (r : BandRow) (j : BlockJob)
    (e : AbelStep) (H : ℚ) (hh : r.hi=some H) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (ok : SignedRangeCell.checkWith test w r H e=true) : PrimeHeightJob r j e := by
  intro n hn hc q hq hs
  have hk := (G21.band_geometry r n hn hc geo degree).1
  have paid := SignedRangeCell.cellWith test oracle pe w r H e hh ok n hn hc hk (by
    intro v hp
    have a : r.cut n r.a ≤ r.cut n e.lo := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast lo)
    have b : r.cut n e.hi ≤ r.cut n r.U := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast up)
    exact ⟨a.trans hp.2,((G22.mem_primesLT_iff.mp hp.1).2).trans_le b⟩)
  rw [point]
  simpa only [OuterKernel.remainderAt,add_zero] using paid q hq hs

#print axioms cellWith
#print axioms jobWith


end ClosedCusp.SignedRangeCell
