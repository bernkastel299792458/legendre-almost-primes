import WideMarks
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Real Finset LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 1500000

def GramSlope (r : BandRow) (rad gain : ℚ) : Prop := OnRow r fun n =>
  ((rad:ℝ)+gain)*((r.tau:ℝ)*logX n)  ≤  gram (gramSupport (r.cut n rad) (r.cut n rad))

theorem baselineSlope (r : BandRow) (rad : ℚ) (hr : 0<rad) (ha : r.Admissible) :
    GramSlope r rad 0 := by
  intro n hn hc
  have et : 0 < (r.tau:ℝ)*logX n := mul_pos (Rat.cast_pos.mpr ha.2.1)
    ((Rat.cast_pos.mpr ha.1).trans_le hc.1)
  have hd : 1<(r.kernel n).D := one_lt_exp_iff.mpr et
  have big := one_lt_rpow hd (Rat.cast_pos.mpr hr)
  have h := (G13.full_gram (r.cut n rad) big.le).1
  have c : log (r.cut n rad) = (rad:ℝ)*((r.tau:ℝ)*logX n) :=
    (log_rpow (zero_lt_one.trans hd) _).trans (by rw [show log (r.kernel n).D = (r.tau:ℝ)*logX n from log_exp _])
  simpa only [Rat.cast_zero,add_zero,c] using h

theorem finiteSlope (r : BandRow) (rad gain top : ℚ) (hr : 0<rad) (ha : r.Admissible)
    (endpt : r.hi=some top) (hg : 0 ≤ gain)
    (price : gain*(r.tau*top)  ≤  1332/1000-12*(expPoint 20 (-(rad*(r.tau*r.lo))/3)).hi) :
    GramSlope r rad gain := by
  intro n hn hc
  let ell := (r.tau:ℝ)*logX n
  let R := r.cut n rad
  have rt := (Rat.cast_pos (K:=ℝ)).mpr ha.2.1
  have ep : 0<ell := mul_pos rt ((Rat.cast_pos.mpr ha.1).trans_le hc.1)
  have er := (Rat.cast_pos (K:=ℝ)).mpr hr
  have hi : ell  ≤  (r.tau:ℝ)*top := mul_le_mul_of_nonneg_left (hc.2 top (by simp [endpt])) rt.le
  have low : (r.tau:ℝ)*r.lo  ≤  ell := mul_le_mul_of_nonneg_left hc.1 rt.le
  have hd : 1<(r.kernel n).D := one_lt_exp_iff.mpr ep
  have r1 : 1<R := one_lt_rpow hd er
  have lg : log R = (rad:ℝ)*ell := (log_rpow (zero_lt_one.trans hd) _).trans (by rw [show log (r.kernel n).D=ell from log_exp _])
  have main := (G13.full_gram R r1.le).2.2
  rw [rpow_def_of_pos (zero_lt_one.trans r1),lg] at main
  have upper := (expPoint_sound 20 (-(rad*(r.tau*r.lo))/3)).2
  have cap := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at cap upper
  have hiE : exp ((rad:ℝ)*ell* -(1/3:ℝ))  ≤  exp (-((rad:ℝ)*(r.tau*r.lo))/3) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left low er.le]
  have gainHi := mul_le_mul_of_nonneg_left hi (Rat.cast_nonneg.mpr hg)
  change ((rad:ℝ)+gain)*ell ≤ gram (gramSupport R R)
  linarith only [main, hiE.trans upper, gainHi, cap]

def tariffOK (r : BandRow) (s : AbelStep) (rad gain : ℚ) : Bool :=
  decide (0<rad ∧ 0 ≤ gain ∧ 0 ≤ r.a ∧ 28 ≤ r.a*(r.tau*r.lo) ∧ rad ≤ 5*r.a ∧
    r.curve=1 ∧ 0 ≤ s.lo ∧ 0 ≤ s.height ∧
    9*(r.U-1/3)*rad^2 ≤ (r.U-s.hi)*(94/100)^2 ∧ oddAmplitude r s.lo  ≤  s.height*(rad+gain))

theorem squareTariff (r : BandRow) (ha : r.Admissible) (degree : r.DegreeOK)
    (s : AbelStep) (rad gain : ℚ) (slope : GramSlope r rad gain)
    (checked : tariffOK r s rad gain=true) : SquareTariff r s rad rad := by
  obtain ⟨rr,gn,an,lo,rel,cv,sl,sh,curve,fee⟩ := of_decide_eq_true checked
  intro n hn hc q hq hleft
  let k := r.kernel n
  let ell := (r.tau:ℝ)*logX n
  let R := r.cut n rad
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
  have ratio : log R ≤ 5*log k.z := by
    rw [zlog,show log R=(rad:ℝ)*ell from cutLog rad]
    have e := (Rat.cast_le (K:=ℝ)).mpr rel
    push_cast at e
    linarith only [mul_le_mul_of_nonneg_right e et.le]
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
  have pay : 9*(k.U-1/3)*(rad:ℝ)^2  ≤  (k.W-k.w q)*(94/100)^2 :=
    ic.trans (mul_le_mul_of_nonneg_right cap (sq_nonneg _))
  have absorb := fullAbsorbs k q valid prime.pos R rad rr' r1 (ld ▸ cutLog rad)
    (rpow_pos_of_pos hd _) z28 ratio (by change (r.curve:ℝ)=1; rw [cv]; norm_num) pay
  have noneLeft : quotientTotal r n q (remainingMarks k q (gramSupport R R))=0 := by
    simp [quotientTotal,weightedTotal,absorb]
  change (k.W-k.w q)*(((1-(r.delta:ℝ))*(2*n)/q)*(1/gram (gramSupport R R)))+_ ≤ _
  rw [noneLeft,add_zero]
  have bound := slope n hn hc
  have gp : 0<gram (gramSupport R R) :=
    lt_of_lt_of_le (mul_pos (add_pos_of_pos_of_nonneg rr' (Rat.cast_nonneg.mpr gn)) et) bound
  have amp := amplitude_le r n q s valid prime.pos sl hleft
  have quote := (Rat.cast_le (K:=ℝ)).mpr fee
  push_cast at quote
  have cost : (k.W-k.w q)*ell  ≤  (s.height:ℝ)*gram (gramSupport R R) := by
    calc _  ≤  ((s.height:ℝ)*(rad+gain))*ell := mul_le_mul_of_nonneg_right (amp.trans quote) et.le
         _ = s.height*(((rad:ℝ)+gain)*ell) := by ring
         _  ≤  _ := mul_le_mul_of_nonneg_left bound (Rat.cast_nonneg.mpr sh)
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have xnn : 0  ≤  X := by
    have delta := (Rat.cast_le (K:=ℝ)).mpr ha.2.2.2.2.1
    push_cast at delta
    dsimp [X]; apply div_nonneg (mul_nonneg (by linarith only [delta]) (by positivity)) qp.le
  have normPrice : (k.W-k.w q)/gram (gramSupport R R)  ≤  (s.height:ℝ)/ell :=
    (div_le_div_iff₀ gp et).mpr cost
  calc _ = X*((k.W-k.w q)/gram (gramSupport R R)) := by dsimp [X]; ring
       _  ≤  X*(s.height/ell) := mul_le_mul_of_nonneg_left normPrice xnn
       _ = r.unitMass n*s.height/q := by dsimp [X,BandRow.unitMass,ell]; ring

#print axioms baselineSlope
#print axioms finiteSlope
#print axioms squareTariff
end
end K1Next.Wide
