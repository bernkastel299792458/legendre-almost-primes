import RestrictedMarks
import WidePlan
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 1500000
def restrictedTariffOK (r : BandRow) (s : AbelStep) (rad gain alpha : ℚ) : Bool :=
  decide (0<rad ∧ 0<rad+gain ∧ 0≤r.a ∧ 28≤r.a*(r.tau*r.lo) ∧ 0≤alpha ∧ alpha≤1 ∧
    1481/1000 ≤ ((1-alpha)*r.a+gain-rad/100000)*(r.tau*r.lo) ∧
    r.curve=1 ∧ 0 ≤ s.lo ∧ 0 ≤ s.height ∧
    9*(r.U-1/3)*(rad+gain)^2 ≤ (r.U-s.hi)*alpha^2 ∧ oddAmplitude r s.lo ≤ s.height*(rad+gain))

theorem restrictedSquareTariff (r : BandRow) (ha : r.Admissible) (degree : r.DegreeOK)
    (s : AbelStep) (rad cut gain alpha : ℚ) (slope : restrictedSlope r rad cut gain)
    (checked : restrictedTariffOK r s rad gain alpha=true) : SquareTariff r s rad cut := by
  obtain ⟨rr,gn,an,lo,a0,a1,tst,cv,sl,sh,curve,fee⟩ := of_decide_eq_true checked
  intro n hn hc q hq hleft
  let k := r.kernel n
  let ell := (r.tau:ℝ)*logX n
  let R := r.cut n rad
  let C := r.cut n cut
  have valid := (G21.band_geometry r n hn hc ha degree).1
  have rt := (Rat.cast_pos (K:=ℝ)).mpr ha.2.1
  have et : 0<ell := mul_pos rt ((Rat.cast_pos.mpr ha.1).trans_le hc.1)
  have rr' := (Rat.cast_pos (K:=ℝ)).mpr rr
  have ld : log k.D=ell := log_exp _
  have hd := zero_lt_one.trans valid.base
  have r1 : 1<R := one_lt_rpow valid.base rr'
  have cutLog (v : ℚ) : log (r.cut n v)=(v:ℝ)*ell :=
    (log_rpow hd _).trans (by change _ = (v:ℝ)*ell; rw [← ld])
  have zlog : log k.z=(r.a:ℝ)*ell := cutLog r.a
  have z28 : 28 ≤ log k.z := by
    rw [zlog]
    have z := (Rat.cast_le (K:=ℝ)).mpr lo
    push_cast at z
    exact z.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.1 rt.le) (Rat.cast_nonneg.mpr an))
  obtain ⟨high,prime⟩ := Nat.mem_primesBelow.mp hq
  have qp : (0:ℝ)<q := by exact_mod_cast prime.pos
  have up : log q/ell  ≤  (s.hi:ℝ) := by
    apply (div_le_iff₀ et).mpr
    rw [← cutLog]
    exact (log_lt_log qp (Nat.lt_ceil.mp high)).le
  have lin : k.w q  ≤  log q/ell-k.V := by
    simpa only [←ld] using (show k.w q ≤ log q/log k.D-k.V from (min_le_right _ _).trans (min_le_left _ _))
  have cap : (r.U:ℝ)-s.hi  ≤  k.W-k.w q := by
    change k.U-(s.hi:ℝ)  ≤  k.U-k.V-k.w q
    linarith only [lin,up]
  have ic := (Rat.cast_le (K:=ℝ)).mpr curve
  push_cast at ic
  have pay : 9*(k.U-1/3)*((rad:ℝ)+gain)^2  ≤  (k.W-k.w q)*(alpha:ℝ)^2 :=
    ic.trans (mul_le_mul_of_nonneg_right cap (sq_nonneg _))

  have strength := (Rat.cast_pos (K:=ℝ)).mpr gn
  have test := (Rat.cast_le (K:=ℝ)).mpr tst
  push_cast at strength test
  have t : 1.481 ≤ ((1-(alpha:ℝ))*(r.a:ℝ)+gain-0.00001*rad)*((r.tau:ℝ)*r.lo) := by
    linarith only [test]
  have absorb := absorbsRestricted k q valid prime.pos R C rad gain alpha r.a ell ((r.tau:ℝ)*r.lo)
    r1 (cutLog rad) (rpow_pos_of_pos hd _) z28 zlog ld (mul_le_mul_of_nonneg_left hc.1 rt.le)
    (mul_pos rt (Rat.cast_pos.mpr ha.1)) (slope n hn hc) strength (Rat.cast_nonneg.mpr a0)
    (by exact_mod_cast a1) t (by change (r.curve:ℝ)=1; rw [cv]; norm_num) pay
  have noneLeft : quotientTotal r n q (remainingMarks k q (gramSupport R C))=0 := by
    simp [quotientTotal,weightedTotal,absorb]
  change (k.W-k.w q)*(((1-(r.delta:ℝ))*(2*n)/q)*(1/gram (gramSupport R C)))+_ ≤ _
  rw [noneLeft,add_zero]
  have bound := slope n hn hc
  have gp : 0<gram (gramSupport R C) :=
    lt_of_lt_of_le (mul_pos strength et) bound
  have amp := amplitude_le r n q s valid prime.pos sl hleft
  have quote := (Rat.cast_le (K:=ℝ)).mpr fee
  push_cast at quote
  have cost : (k.W-k.w q)*ell  ≤  (s.height:ℝ)*gram (gramSupport R C) := by
    calc _  ≤  ((s.height:ℝ)*(rad+gain))*ell := mul_le_mul_of_nonneg_right (amp.trans quote) et.le
         _ = s.height*(((rad:ℝ)+gain)*ell) := by ring
         _  ≤  _ := mul_le_mul_of_nonneg_left bound (Rat.cast_nonneg.mpr sh)
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have xnn : 0  ≤  X := by
    have delta := (Rat.cast_le (K:=ℝ)).mpr ha.2.2.2.2.1
    push_cast at delta
    dsimp [X]; apply div_nonneg (mul_nonneg (by linarith only [delta]) (by positivity)) qp.le
  have normPrice : (k.W-k.w q)/gram (gramSupport R C)  ≤  (s.height:ℝ)/ell :=
    (div_le_div_iff₀ gp et).mpr cost
  calc _ = X*((k.W-k.w q)/gram (gramSupport R C)) := by dsimp [X]; ring
       _  ≤  X*(s.height/ell) := mul_le_mul_of_nonneg_left normPrice xnn
       _ = r.unitMass n*s.height/q := by dsimp [X,BandRow.unitMass,ell]; ring

def restrictedJobCheck (r : BandRow) (j : BlockJob) (sel : Option (List ℕ)) (rad cut gain alpha : ℚ) : Bool :=
  decide (j.model = .square rad cut 1) &&
    (partSteps j sel).all (fun s => squareCellOK r s rad cut && restrictedTariffOK r s rad gain alpha)

theorem restrictedJobFees (r : BandRow) (ha : r.Admissible) (degree : r.DegreeOK)
    (j : BlockJob) (sel : Option (List ℕ)) (rad cut gain alpha : ℚ) (slope : restrictedSlope r rad cut gain)
    (ck : restrictedJobCheck r j sel rad cut gain alpha = true) :
    ∀ s ∈ partSteps j sel, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨hm,fees⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨geo,price⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fees s hs)
  apply squareCell_price H25.squareAPI r j s rad cut (of_decide_eq_true hm) geo
    (fun n hn hc => (G21.band_geometry r n hn hc ha degree).1)
  · have d := (Rat.cast_le (K:=ℝ)).mpr ha.2.2.2.2.1
    push_cast at d
    exact ⟨Rat.cast_nonneg.mpr ha.2.2.2.1, d⟩
  · exact restrictedSquareTariff r ha degree s rad cut gain alpha slope price


#print axioms restrictedJobFees
end
end K1Next.Wide
