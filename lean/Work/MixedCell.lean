import MixedZero
namespace LegendreP2.Proofs.S8MixedCell
open LegendreP2.Skeleton LegendreP2.Interval G25 H25 K2 K2.PhaseSquareA Finset S9Weighted S9Wide
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

structure Cert where
  big : SecondaryGram.Quote
  small : SecondaryGram.Quote
  logCutHi : ℚ
  alpha : ℚ
  ratio : ℚ
  deriving Repr

def Cert.proxy (v : Cert) : Quote := ⟨v.big.cut,0,0,0,0,0,0,v.ratio⟩

def bill (v : Cert) (r : BandRow) (e : AbelStep) (hi : ℚ) : ℚ :=
  let R := (v.big.radius:ℚ); let A := (v.small.radius:ℚ);let g := v.big.floor;let a := v.alpha
  amplitude r e*(r.tau*hi)*((1-a^2)/g+a^2/v.small.floor +
    (v.ratio^2*((1-a)^2*(Q5.PhaseUniform.phaseCostU v.big.radius*R^4/g^2)/(4*r.delta))+
    v.ratio*(2*a*(1-a)*(R*A)+a^2*A^2))/(1-r.delta))

def check (v : Cert) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let a := v.alpha;let g:=v.big.floor;let B:ℚ:=v.small.cut;let rho:=B/(B-1);let E:=r.tau*r.lo
  geometryCheck r hi e && v.proxy.radiusCheck r e && v.proxy.widthCheck r e &&
  v.big.check v.big.cut && v.small.check v.big.cut &&
  decide (v.small.radius≤v.big.radius ∧ 2≤v.small.cut ∧ 0≤a ∧ a≤1 ∧
    B ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo ∧ (v.big.cut:ℚ) ≤ (expPoint 16 v.logCutHi).lo ∧
    bill v r e hi ≤ e.height) &&
  ClosedCusp.ZeroPanels.check (a+(1-a)*(1-rho*(v.big.logHi+37/25)/g)) ((1-a)*(rho/g)) E
    (curvature r) r.V (amplitude r e) 13 (r.tau*r.a*r.lo) v.logCutHi

theorem leaf (pe : LegendreInputs.PrimeEstimates) (v : Cert) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi=some hi) (tested : check v r hi e=true) (n : ℕ) (hn : 1≤n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y) : singletonPaid r n e := by
  classical
  simp only [check,Bool.and_eq_true] at tested
  obtain ⟨⟨⟨⟨⟨⟨geo,rad⟩,wid⟩,main⟩,aux⟩,all⟩,panels⟩ := tested
  obtain ⟨leR,b2,a0,a1,az,upC,pay⟩ := of_decide_eq_true all
  obtain ⟨bigSize,_,bigPos,bigGram⟩ := SecondaryGram.Quote.sound pe main
  obtain ⟨smallSize,leC,smallPos,smallGram⟩ := SecondaryGram.Quote.sound pe aux

  -- The decision procedure reduces by definition, so sibling modules can import this proof together.
  obtain ⟨C2,CR,_,_,_,lrUp,_⟩ := of_decide_eq_true main
  have hr : 1<(v.big.radius:ℝ) := by exact_mod_cast bigSize
  have lr := S8FastLog.upper_sound (by omega : 0 < v.big.radius) lrUp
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
  apply S8Mixed.mixed_empty pe r n q v.big.radius v.big.cut v.small.radius v.small.cut hn ⟨prime,hz,hy⟩ hk dpos (by omega) (by omega) leR leC
    ⟨Nat.cast_pos.mpr (by omega),by simpa only [Rat.cast_natCast] using dom.cut⟩ v.alpha (amplitude r e) v.ratio v.big.floor v.small.floor ((r.tau:ℝ)*hi) e.height
    (Rat.cast_nonneg.mpr a0) (by exact_mod_cast a1) K0 dom.amp (Rat.cast_pos.mpr bigPos) bigGram
    (Rat.cast_pos.mpr smallPos) smallGram dom.ell_pos dom.ell_hi dom.quotient
  · intro p pm
    have pp := (mem_filter.mp pm).2.1
    have zp := (mem_filter.mp pm).2.2.1
    have psmall : (v.small.cut:ℝ) ≤ p := atZ.trans zp
    have outside : p∉gramSupport (v.small.radius:ℝ) v.small.cut := by
      intro m
      exact (not_lt_of_ge psmall) ((mem_filter.mp m).2.2.2 p (Nat.mem_primeFactors.mpr ⟨pp,dvd_rfl,pp.ne_zero⟩))
    have pc : (p:ℝ)<v.big.cut := (mem_filter.mp (mem_filter.mp pm).1).2.2.2 p (Nat.mem_primeFactors.mpr ⟨pp,dvd_rfl,pp.ne_zero⟩)
    have atCut : p∈pairSupport (r.kernel n) (gramSupport (v.big.cut:ℝ) v.big.cut) q :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr pc),(mem_filter.mp (mem_filter.mp pm).1).2⟩,(mem_filter.mp pm).2⟩
    have b1 : 1<(v.small.cut:ℝ) := by exact_mod_cast b2
    let rho := (v.small.cut:ℝ)/(v.small.cut-1)
    have bp : 0<(v.small.cut:ℝ)-1 := by linarith
    have r1 : 1≤rho := (le_div_iff₀ bp).mpr (by linarith)
    have rz : (v.small.cut:ℝ) ≤rho*(v.small.cut-1) := by dsimp [rho];rw [div_mul_cancel₀ _ bp.ne']
    obtain ⟨lin,cf⟩ := S9OpenRates.restrictedFacts pm ellmin dom.ell_lo rfl hr (Rat.cast_pos.mpr bigPos) bigGram lr b1 psmall r1 rz
    have quad := dom.prime_weight p (by simpa only [Rat.cast_natCast] using atCut)
    have upper := ((Rat.cast_le (K:=ℝ)).mpr upC).trans (expPoint_sound 16 v.logCutHi).1
    have lu : Real.log (p:ℝ) ≤ (v.logCutHi:ℝ) := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr pp.pos)).mpr (pc.le.trans (by exact_mod_cast upper))
    have ll : (r.tau:ℝ)*r.a*r.lo ≤ Real.log p := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr pp.pos)).mpr (zExp.trans zp)
    have cf' : (v.alpha:ℝ)+(1-v.alpha)*(1-rho*(v.big.logHi+37/25)/v.big.floor) + ((1-v.alpha)*(rho/v.big.floor))*Real.log p ≤
        1+S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut) (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha p := by
      rw [S8Mixed.singleton];simp [S8Mixed.supported,outside]
      have a1' : (v.alpha:ℝ)≤1 := by exact_mod_cast a1
      have v' := mul_le_mul_of_nonneg_left cf (sub_nonneg.mpr a1')
      change _ ≤ (1-(v.alpha:ℝ))*(1+selbergCoeff _ p)+v.alpha
      dsimp [rho] at *;push_cast at *;linarith only [v']
    have ans := ClosedCusp.ZeroPanels.sound (x:=Real.log (p:ℝ)) (w:=(r.kernel n).w p) (s:=1+S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut) (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha p) 13 panels
    push_cast at ans
    exact ans ll lu lin (by simpa only [curvature,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using quad) cf'
  · have z := (Rat.cast_le (K:=ℝ)).mpr pay
    unfold bill at z;push_cast at z;exact z

inductive Tree where
  | leaf (v : Cert)
  | split (l h : Tree)

def verify : Tree → BandRow → ℚ → AbelStep → Bool
  | .leaf v,r,h,e => check v r h e
  | .split l u,r,h,e => let m:=(r.lo+h)/2; verify l (restrictWindow r r.lo m) m e && verify u (restrictWindow r m h) h e

theorem treeSound (pe : LegendreInputs.PrimeEstimates) (t : Tree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : verify t r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf v => exact leaf pe v hh ok n hn hc hk domain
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
end LegendreP2.Proofs.S8MixedCell
