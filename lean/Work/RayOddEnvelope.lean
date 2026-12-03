import LegendreP2.Proofs.H28.FreqSpatialChecker
import LegendreP2.Proofs.H28.FreqRayMoments
import LegendreP2.Proofs.G26.TailPower
namespace K1Next.Wide.RayOdd
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G28 H28 Finset Real
noncomputable section
set_option maxHeartbeats 2000000
theorem geomBound (p : ℝ) (quarter : 1/4 ≤ p) (m : ℕ) :
    0 ≤ primeGeom p m ∧ primeGeom p m ≤ 7 ∧ 0 ≤ modulusGeom p ∧ modulusGeom p ≤ 7 := by
  have base : (2:ℝ)^(-(1/4):ℝ) < 6/7 := by interval_cert 30 16
  have scale : dyadicRatio p ≤ 6/7 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg quarter)).trans base.le
  have pos : 0<1-dyadicRatio p := by linarith only [scale]
  have nonneg : 0≤dyadicRatio p := rpow_nonneg (by norm_num) _
  have powpos := pow_nonneg nonneg m
  have powle := pow_le_one₀ nonneg (show dyadicRatio p ≤ 1 by linarith only [scale]) (n:=m)
  have up : modulusGeom p ≤ 7 := by
    unfold modulusGeom; rw [←one_div]; apply (div_le_iff₀ pos).mpr;linarith only [scale]
  refine ⟨div_nonneg (by linarith only [powle]) pos.le,?_,inv_nonneg.mpr pos.le,up⟩
  apply le_trans _ up
  unfold primeGeom modulusGeom;rw [←one_div]
  exact div_le_div_of_nonneg_right (by linarith only [powpos]) pos.le

theorem axisBound (m : ℕ) (u s c t phi p q extra gap : ℝ)
    (p0 : 1/4 ≤ p) (q0 : 1/4 ≤ q) (t0 : 0≤t) (c0 : 0≤c) (c1 : c≤1)
    (g : u*p+s*q+phi-1/2+extra ≤ -gap) :
    normalizedAxis m u s c t phi p q * exp (extra*t) ≤ 49*exp (-gap*t) := by
  have pp := geomBound p p0 m
  have qq := geomBound q q0 m
  have cp := rpow_nonneg c0 q
  have cl : c^q ≤ (1:ℝ) := (rpow_le_rpow c0 c1 (by linarith only [q0])).trans_eq (one_rpow _)
  have nums : c^q*primeGeom p m*modulusGeom q ≤ 49 := by
    calc _ ≤ 1*7*7 := mul_le_mul (mul_le_mul cl pp.2.1 pp.1 (by norm_num)) qq.2.2.2 qq.2.2.1 (by norm_num)
         _ = _ := by norm_num
  unfold normalizedAxis
  rw [mul_assoc (c^q*primeGeom p m*modulusGeom q), ← exp_add]
  apply mul_le_mul nums _ (exp_nonneg _) (by norm_num)
  apply exp_le_exp.mpr
  simpa only [add_mul] using mul_le_mul_of_nonneg_right g t0
def slope (outer : Bool) (u s phi p q extra : ℝ) : ℝ :=
  if outer then u*p+s*q+phi-1/2+extra else u*q+s*p+phi-1/2+extra
theorem orientedAxis (outer : Bool) (m : ℕ) (u s c t phi p q extra gap : ℝ)
    (p0 : 1/4 ≤ p) (q0 : 1/4 ≤ q) (t0 : 0≤t) (c0 : 0≤c) (c1 : c≤1)
    (g : slope outer u s phi p q extra ≤ -gap) :
    oriented outer (normalizedAxis m u s c t phi) p q * exp (extra*t) ≤ 49*exp (-gap*t) := by
  cases outer
  · exact axisBound m u s c t phi q p extra gap q0 p0 t0 c0 c1 g
  · exact axisBound m u s c t phi p q extra gap p0 q0 t0 c0 c1 g

theorem rayEnvelope (v : OddSpectrum) (m : ℕ) (u s t k gap d P alpha tau : ℝ)
    (M : FrequencyPower → ℝ) (tt : 10≤t) (d0 : 0≤d) (d1 : d≤1)
    (pn : 0≤P) (pc : P≤3*t) (al0 : 0≤alpha) (al1 : alpha≤1)
    (ta0 : 0≤tau) (ta1 : tau≤1)
    (mp : ∀ p, 0≤M p) (mf : M .flat≤2*t) (mi : M .invRoot ≤ 2)
    (mq : M .fourthRoot ≤ 3*exp ((k/4)*t))
    (one : slope v.primeOuter u s 0 1 (1/2) 0 ≤ -gap)
    (two : slope v.primeOuter u s 0 (1/2) 1 0 ≤ -gap)
    (three : slope v.primeOuter u s (-1/2) (3/2) (3/2) 0 ≤ -gap)
    (four : slope v.primeOuter u s (1/4) (1/4) (3/4) (k/4) ≤ -gap) :
    oddNormalized v m u s (10331/100000) d t P alpha tau t M ≤ 2000*t^3*exp (-gap*t) := by
  let a : ℝ := if v.primeOuter then d else 33/128
  let b : ℝ := if v.primeOuter then 33/128 else d
  let A (phi p q : ℝ) := oriented v.primeOuter (normalizedAxis m u s (10331/100000) t phi) p q
  let E := exp (-gap*t)
  let F := exp ((k/4)*t)
  have a0 : 0≤a := by dsimp [a];split <;> first | assumption | norm_num
  have a1 : a≤1 := by dsimp [a];split <;> first | assumption | norm_num
  have b0 : 0≤b := by dsimp [b];split <;> first | assumption | norm_num
  have b1 : b≤1 := by dsimp [b];split <;> first | assumption | norm_num
  have t0 : 1≤t := by linarith only [tt]
  have tn : 0≤t := by linarith only [tt]
  have en : 0≤E := exp_nonneg _
  have fn : 0≤F := exp_nonneg _
  have z (phi p q x : ℝ) (h1 : 1/4≤p) (h2 : 1/4≤q) (hs : slope v.primeOuter u s phi p q x ≤ -gap) :
      A phi p q * exp (x*t) ≤ 49*E :=
    orientedAxis _ m u s _ t phi p q x gap h1 h2 tn (by norm_num) (by norm_num) hs
  have q1 : A 0 1 (1/2)≤49*E := by simpa using z _ _ _ _ (by norm_num) (by norm_num) one
  have q2 : A 0 (1/2) 1≤49*E := by simpa using z _ _ _ _ (by norm_num) (by norm_num) two
  have q3 : A (-1/2) (3/2) (3/2)≤49*E := by simpa using z _ _ _ _ (by norm_num) (by norm_num) three
  have q4 : A (1/4) (1/4) (3/4)*F≤49*E := z _ _ _ _ (by norm_num) (by norm_num) four
  have coeff1 : sqrt (a*(33/128)*b) ≤ 1 := by
    apply (sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    calc _ ≤ 1*1*1 := mul_le_mul (mul_le_mul a1 (by norm_num) (by norm_num) (by norm_num)) b1 b0 (by norm_num)
         _ = _ := by norm_num
  have coeff2 : b*sqrt (a*P) ≤ 3*t := by
    have h : sqrt (a*P)≤3*t := (sqrt_le_iff).mpr ⟨by positivity, by
      have h : a*P≤3*t := (mul_le_mul_of_nonneg_right a1 pn).trans (by simpa using pc)
      nlinarith only [h,sq_nonneg (t-1),tt]⟩
    simpa using mul_le_mul b1 h (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)
  have coeff3 : sqrt (a*b*t/(2*Real.pi))*sqrt 2 ≤ 2*t := by
    have h : a*b*t/(2*Real.pi)≤t := by
      apply (div_le_iff₀ (by positivity)).mpr
      have ab : a*b≤1 := (mul_le_mul a1 b1 b0 (by norm_num)).trans_eq (by ring)
      nlinarith only [mul_le_mul_of_nonneg_right ab tn,mul_le_mul_of_nonneg_right pi_gt_three.le tn,tn]
    have sq : sqrt (a*b*t/(2*Real.pi))≤t := (sqrt_le_iff).mpr ⟨tn, by nlinarith only [h,tt,sq_nonneg (t-1)]⟩
    have rt : sqrt 2 ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    simpa [mul_comm] using mul_le_mul sq rt (sqrt_nonneg _) tn
  have rpow2 : (2/Real.pi)^(1/4:ℝ)≤1 := (rpow_le_rpow (by positivity) (by
    apply (div_le_one pi_pos).mpr;linarith only [pi_gt_three]) (by norm_num : (0:ℝ)≤1/4)).trans_eq (one_rpow _)
  have tail : exp (-(t/2)) ≤ 1/2 := by
    rw [exp_neg,←one_div]; apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Real.add_one_le_exp (t/2),tt]
  have rp : ((1+2*exp (-(t/2)))/2)^(1/4:ℝ) ≤ 1 :=
    (rpow_le_rpow (by positivity) (by linarith only [tail]) (by norm_num : (0:ℝ)≤1/4)).trans_eq (one_rpow _)
  have sa : sqrt a ≤ 1 := by simpa using sqrt_le_sqrt a1
  have coeff4 : 4*(2/Real.pi)^(1/4:ℝ)*sqrt a*b*((1+2*exp (-(t/2)))/2)^(1/4:ℝ) ≤ 4 := by
    calc _ ≤ (4:ℝ)*1*1*1*1 := by gcongr
         _ = _ := by ring
  have axpos (phi p q : ℝ) (a0 : 1/4≤p) (b0 : 1/4≤q) : 0≤A phi p q := by
    have h (p q : ℝ) (p0 : 1/4≤p) (q0 : 1/4≤q) : 0≤normalizedAxis m u s (10331/100000) t phi p q :=
      mul_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) (geomBound p p0 m).1) (geomBound q q0 m).2.2.1) (exp_nonneg _)
    cases dir : v.primeOuter <;> simp only [A,oriented,dir,ite_true,ite_false,Bool.false_eq_true]
    · exact h q p b0 a0
    · exact h p q a0 b0
  have f1 := mul_le_mul (mul_le_mul coeff1 mf (mp _) (by norm_num)) q1 (axpos _ _ _ (by norm_num) (by norm_num)) (by positivity : 0≤1*(2*t))
  have f2 := mul_le_mul (mul_le_mul coeff2 mf (mp _) (by positivity)) q2 (axpos _ _ _ (by norm_num) (by norm_num)) (by positivity : 0≤3*t*(2*t))
  have f3 := mul_le_mul (mul_le_mul coeff3 mi (mp _) (by positivity)) q3 (axpos _ _ _ (by norm_num) (by norm_num)) (by positivity : 0≤2*t*2)
  have f4 := mul_le_mul (mul_le_mul coeff4 mq (mp _) (by norm_num)) (le_refl (A (1/4) (1/4) (3/4))) (axpos _ _ _ (by norm_num) (by norm_num)) (by positivity : 0≤4*(3*F))
  have f4' : 4*(3*F)*A (1/4) (1/4) (3/4) ≤ 12*(49*E) := by linarith only [q4]
  have all := add_le_add (add_le_add (add_le_add f1 f2) f3) (f4.trans f4')
  have head : tau*t*alpha ≤ t := by simpa using mul_le_mul (mul_le_mul_of_nonneg_right ta1 tn) al1 al0 (by positivity : 0≤1*t)
  have nn : 0≤tau*t*alpha := by positivity
  apply (mul_le_mul_of_nonneg_left all nn).trans
  apply (mul_le_mul_of_nonneg_right head (by positivity)).trans
  change t*(1*(2*t)*(49*E)+3*t*(2*t)*(49*E)+2*t*2*(49*E)+12*(49*E))≤2000*t^3*E
  have p1 : t≤t^2 := by nlinarith only [tt,sq_nonneg (t-1)]
  have p2 : t^2≤t^3 := by nlinarith only [mul_le_mul_of_nonneg_right t0 (sq_nonneg t)]
  have p3 : t≤t^3 := p1.trans p2
  nlinarith only [mul_le_mul_of_nonneg_right p2 en,mul_le_mul_of_nonneg_right p3 en,mul_nonneg (pow_nonneg tn 3) en]
#print axioms rayEnvelope
end
end K1Next.Wide.RayOdd
