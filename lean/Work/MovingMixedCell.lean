import MovingCore
import SmallGramQuote
import S9High.GlobalAbel

-- MovingMixScalar
namespace ClosedCusp.MovingMix
open LegendreP2.Skeleton LegendreP2.Proofs G25 H25 K2.PhaseSquareA MovingRadius
set_option maxHeartbeats 0

theorem cross {u scale R m A α : ℝ} (up : 0 < u) (rp : 0 < m) (mr : m ≤ R)
    (a0 : 0 ≤ A) (sub : A ≤ R) (f0 : 0 ≤ α) (f1 : α ≤ 1)
    (four : u^2*R^4 ≤ scale^4) :
    u*(2*α*(1-α)*(R*A)+α^2*A^2) ≤ 2*α*(scale^2*A/m) := by
  have r0 := rp.le.trans mr
  have square : u*R^2 ≤ scale^2 := by
    apply (sq_le_sq₀ (mul_nonneg up.le (sq_nonneg R)) (sq_nonneg scale)).mp
    convert four using 1 <;> ring
  have once : u*(R*A) ≤ scale^2*A/m := by
    apply (le_div_iff₀ rp).mpr
    calc u*(R*A)*m = (u*R*m)*A := by ring
         _ ≤ (u*R*R)*A := by gcongr
         _ ≤ scale^2*A := by apply mul_le_mul_of_nonneg_right _ a0;convert square using 1 <;> ring
  have auxiliary : u*A^2 ≤ scale^2*A/m :=
    (mul_le_mul_of_nonneg_left (by simpa [sq] using mul_le_mul_of_nonneg_right sub a0) up.le).trans once
  let T:=scale^2*A/m
  have tpos : 0 ≤ T := div_nonneg (mul_nonneg (sq_nonneg _) a0) rp.le
  have p : 0 ≤ 2*α*(1-α) := mul_nonneg (by linarith) (sub_nonneg.mpr f1)
  calc u*(2*α*(1-α)*(R*A)+α^2*A^2) = 2*α*(1-α)*(u*(R*A))+α^2*(u*A^2) := by ring
       _ ≤ 2*α*(1-α)*T+α^2*T := add_le_add (mul_le_mul_of_nonneg_left once p) (mul_le_mul_of_nonneg_left auxiliary (sq_nonneg _))
       _ ≤ 2*α*T := by nlinarith only [mul_nonneg (sq_nonneg α) tpos]

theorem scalar {α E H K g small u pc R A δ corr top bill : ℝ}
    (f0 : 0 ≤ α) (f1 : α ≤ 1) (ep : 0 ≤ E) (eH : E ≤ H) (kp : 0 ≤ K)
    (gp : 0 < g) (smallPos : 0 < small) (unit : 0 < 1-δ) (delta : 0 < δ)
    (cp : 0 ≤ corr) (tp : 0 ≤ top)
    (phase : u^2*(pc*R^4/g^2/(4*δ))/(1-δ) ≤ corr/g^2)
    (mixed : u*(2*α*(1-α)*(R*A)+α^2*A^2)/(1-δ) ≤ top)
    (budget : E/g+corr*E/g^2 ≤ bill) :
    K*E*((1-α^2)/g+α^2/small+
      (u^2*((1-α)^2*(pc*R^4/g^2)/(4*δ))+u*(2*α*(1-α)*(R*A)+α^2*A^2))/(1-δ)) ≤ 
      K*((1-α^2)*bill + α^2*H/small + top*H) := by
  have pos : 0 ≤ 1-α := sub_nonneg.mpr f1
  have w : 0 ≤ 1-α^2 := by nlinarith only [mul_nonneg pos (by linarith : 0 ≤ 1+α)]
  have w2 : (1-α)^2 ≤ 1-α^2 := by nlinarith only [mul_nonneg f0 pos]
  have q : 0 ≤ corr/g^2 := div_nonneg cp (sq_nonneg _)
  have p1 := (mul_le_mul_of_nonneg_left phase (sq_nonneg (1-α))).trans (mul_le_mul_of_nonneg_right w2 q)
  rw [mul_assoc K E]
  apply mul_le_mul_of_nonneg_left _ kp
  calc E*((1-α^2)/g + α^2/small + (u^2*((1-α)^2*(pc*R^4/g^2)/(4*δ)) + u*(2*α*(1-α)*(R*A)+α^2*A^2))/(1-δ))
      = E*((1-α^2)/g+α^2/small + (1-α)^2*(u^2*(pc*R^4/g^2/(4*δ))/(1-δ))+u*(2*α*(1-α)*(R*A)+α^2*A^2)/(1-δ)) := by ring
    _ ≤ E*((1-α^2)/g + α^2/small +(1-α^2)*(corr/g^2)+top) := by gcongr
    _ = (1-α^2)*(E/g+corr*E/g^2)+α^2*E/small+top*E := by ring
    _ ≤ (1-α^2)*bill+α^2*H/small+top*H := by gcongr

theorem physicalAux (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n q R C A B : ℕ)
    (hn : 0 < n) (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y)
    (hk : (r.kernel n).Valid) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hr : 1 < R) (ha : 1 < A)
    (subR : A ≤ R) (subC : B ≤ C) (cut : 0 < (C:ℝ) ∧ (C:ℝ) ≤ (r.kernel n).cut q)
    (α K E H g small scale m corr Pc bill top h : ℝ) (f0 : 0 ≤ α) (f1 : α ≤ 1) (kp : 0 ≤ K)
    (amp : (r.kernel n).W-(r.kernel n).w q ≤ K) (ep : 0 < E) (eH : E ≤ H) (coord : (r.tau:ℝ)*logX n=E)
    (gp : 0 < g) (gBound : g ≤ gram (gramSupport (R:ℝ) C)) (smallPos : 0 < small)
    (smallGram : small ≤ gram (gramSupport (A:ℝ) B)) (mp : 0 < m) (mr : m ≤ (R:ℝ))
    (sp : 0 ≤ scale) (rad : R=radius scale ((q:ℝ)/(2*n))) (ph : (Q5.PhaseUniform.phaseCostU R:ℝ) ≤ Pc)
    (corrPos : 0 ≤ corr) (pc : Pc*scale^4 ≤ corr*(4*r.delta*(1-r.delta)))
    (topPos : 0 ≤ top) (pair : (2*α*(scale^2*A/m))/(1-r.delta) ≤ top)
    (env : E/g+corr*E/g^2 ≤ bill)
    (empty : ∀ p∈pairSupport (r.kernel n) (gramSupport (R:ℝ) C) q,
      (r.kernel n).w p ≤ K*(1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (A:ℝ) B) α p)^2)
    (pay : K*((1-α^2)*bill+α^2*H/small+top*H) ≤ h) : outerCharge r n q ≤ r.unitMass n*h/q := by
  let u:ℝ := (q:ℝ)/(2*n)
  have up : 0 < u := div_pos (Nat.cast_pos.mpr hq.1.pos) (by positivity)
  have shape : u^2*(R:ℝ)^4 ≤ scale^4 := by simpa only [rad] using fourth scale u sp up
  have pp : 0 ≤ (Q5.PhaseUniform.phaseCostU R:ℝ) := by exact_mod_cast Q5.PhaseUniform.phaseCostU_nonneg R
  have den : 0 < 1-(r.delta:ℝ) := by linarith only [hd.2]
  have dd : 0 < 4*(r.delta:ℝ)*(1-r.delta) := mul_pos (mul_pos (by norm_num) hd.1) den
  have tmp : u^2*((Q5.PhaseUniform.phaseCostU R:ℝ)*(R:ℝ)^4) ≤ corr*(4*r.delta*(1-r.delta)) := by
    calc _ = (Q5.PhaseUniform.phaseCostU R:ℝ)*(u^2*(R:ℝ)^4) := by ring
         _ ≤ Pc*scale^4 := mul_le_mul ph shape (by positivity) (pp.trans ph)
         _ ≤ _ := pc
  have t : u^2*((Q5.PhaseUniform.phaseCostU R:ℝ)*(R:ℝ)^4/g^2/(4*r.delta))/(1-r.delta) ≤ corr/g^2 := by
    calc _ = (u^2*((Q5.PhaseUniform.phaseCostU R:ℝ)*(R:ℝ)^4)/(4*r.delta*(1-r.delta)))/g^2 := by field_simp [gp.ne',hd.1.ne',den.ne'] <;> ring
         _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ dd).mpr tmp) (sq_nonneg _)
  have mx := cross up mp mr (Nat.cast_nonneg A) (Nat.cast_le.mpr subR) f0 f1 shape
  apply S8Mixed.mixed_empty pe r n q R C A B hn hq hk hd hr ha subR subC cut α K u g small E h f0 f1 kp amp gp gBound smallPos smallGram (by rwa [coord]) coord.le le_rfl empty
  exact (scalar f0 f1 ep.le eH kp gp smallPos den hd.1 corrPos topPos t ((div_le_div_of_nonneg_right mx den.le).trans pair) env).trans pay

theorem physical (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n q R C A : ℕ)
    (hn : 0 < n) (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y)
    (hk : (r.kernel n).Valid) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hr : 1 < R) (ha : 1 < A)
    (subR : A ≤ R) (subC : A ≤ C) (cut : 0 < (C:ℝ) ∧ (C:ℝ) ≤ (r.kernel n).cut q)
    (α K E H g small scale m corr Pc bill top h : ℝ) (f0 : 0 ≤ α) (f1 : α ≤ 1) (kp : 0 ≤ K)
    (amp : (r.kernel n).W-(r.kernel n).w q ≤ K) (ep : 0 < E) (eH : E ≤ H) (coord : (r.tau:ℝ)*logX n=E)
    (gp : 0 < g) (gBound : g ≤ gram (gramSupport (R:ℝ) C)) (smallPos : 0 < small)
    (smallGram : small ≤ gram (gramSupport (A:ℝ) A)) (mp : 0 < m) (mr : m ≤ (R:ℝ))
    (sp : 0 ≤ scale) (rad : R=radius scale ((q:ℝ)/(2*n))) (ph : (Q5.PhaseUniform.phaseCostU R:ℝ) ≤ Pc)
    (corrPos : 0 ≤ corr) (pc : Pc*scale^4 ≤ corr*(4*r.delta*(1-r.delta)))
    (topPos : 0 ≤ top) (pair : (2*α*(scale^2*A/m))/(1-r.delta) ≤ top)
    (env : E/g+corr*E/g^2 ≤ bill)
    (empty : ∀ p∈pairSupport (r.kernel n) (gramSupport (R:ℝ) C) q,
      (r.kernel n).w p ≤ K*(1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (A:ℝ) A) α p)^2)
    (pay : K*((1-α^2)*bill+α^2*H/small+top*H) ≤ h) : outerCharge r n q ≤ r.unitMass n*h/q :=
  physicalAux pe r n q R C A A hn hq hk hd hr ha subR subC cut α K E H g small scale m corr Pc bill top h
    f0 f1 kp amp ep eH coord gp gBound smallPos smallGram mp mr sp rad ph corrPos pc topPos pair env empty pay

theorem outsideCut {A B p : ℕ} (prime : p.Prime) (bound : (B:ℝ) ≤ p) :
    p ∉ gramSupport (A:ℝ) B := by
  intro mem
  exact (not_lt_of_ge bound) ((Finset.mem_filter.mp mem).2.2.2 p
    (Nat.mem_primeFactors.mpr ⟨prime,dvd_rfl,prime.ne_zero⟩))

#print axioms physicalAux
#print axioms outsideCut

#print axioms cross
#print axioms scalar
#print axioms physical
end ClosedCusp.MovingMix

-- MovingMixSign
namespace ClosedCusp.MovingMix
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G25 H25 K2.PhaseSquareA Finset MovingRadius
set_option maxHeartbeats 0

theorem signs {r : BandRow} {n q R C D : ℕ} {E E0 rho g beta base : ℝ}
    {A B α lo hi K : ℚ} (eqE : (r.tau:ℝ)*logX n=E) (ep : 0 < E0) (e : E0 ≤ E)
    (gp : 0 < g) (hr : 1 < (R:ℝ)) (hp : 0 < Real.log R+beta)
    (gram : Real.log R+beta ≤ gram (gramSupport (R:ℝ) C)) (upper : Real.log R+beta ≤ g*E)
    (top : Real.log C ≤ (hi:ℝ)*E) (start : (lo:ℝ) ≤ r.a) (bp : 1 < base)
    (below : base ≤ (r.kernel n).z) (small : (D:ℝ) ≤ base) (alpha : (α:ℝ) ≤ 1)
    (rhoOne : 1 ≤ rho) (frac : base ≤ rho*(base-1)) (bd : beta ≤ 1.48)
    (axis : 1.48-beta ≤ Real.log base)
    (ca : (A:ℝ) ≤ 1-rho+rho*((beta-1.48)/(g*E0))) (cb : (B:ℝ) ≤ rho/g)
    (sign : BernsteinPanels.check (α+(1-α)*A) ((1-α)*B) 1 (curvature r) r.V K 13 lo hi=true) :
    ∀ p∈pairSupport (r.kernel n) (gramSupport (R:ℝ) C) q,
      (r.kernel n).w p ≤ K*(1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (D:ℝ) D) α p)^2 := by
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
  have ab := axis.trans (Real.log_le_log (by linarith) pl)
  have sig := signed_normal hp hp epos gp (by linarith : 0 ≤ rho) le_rfl upper
    (by linarith only [ab] : 0 ≤ Real.log p+beta-1.48) (by linarith only [logR] : 0 ≤ Real.log R+1.48-Real.log p)
    (show 1-rho*((Real.log R+1.48-Real.log p)/(Real.log R+beta)) ≤ 1+selbergCoeff (gramSupport (R:ℝ) C) p by
      convert coeff using 1 <;> ring)
  have cf := (affineFloor ep e gp (by linarith : 0 ≤ rho) lognon bd ca cb).trans sig
  have away : p∉gramSupport (D:ℝ) D := by
    intro m
    exact (not_lt_of_ge (small.trans pl)) (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp m).1))
  have tilted : ((α+(1-α)*A:ℚ):ℝ) + (((1-α)*B:ℚ):ℝ)*(Real.log p/E) ≤ 
      1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (D:ℝ) D) α p := by
    rw [S8Mixed.singleton]
    simp only [S8Mixed.supported,if_neg away,add_zero,mul_one]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left cf (sub_nonneg.mpr alpha)]
  exact BernsteinPanels.sound (w:=(r.kernel n).w p) (s:=1+S8Mixed.blend (gramSupport (R:ℝ) C) (gramSupport (D:ℝ) D) α p)
    13 sign low high (by simpa using lin) (by simpa using curv) tilted

#print axioms signs
end ClosedCusp.MovingMix

-- MovingMixFloor
namespace ClosedCusp.MovingMix
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval
set_option maxHeartbeats 0

/-- Uniform restriction loss for a moving real Gram floor. -/
theorem restrictGram (pe : LegendreInputs.PrimeEstimates) (R C : ℕ) (a b loss : ℚ) (base : ℝ)
    (cp : 1 < C) (cr : C ≤ R) (seven : 7 ≤ a) (order : a ≤ b)
    (low : (a:ℝ) ≤ Real.log C) (up : Real.log (R:ℝ) ≤ (b:ℝ))
    (known : base ≤ gram (gramSupport (R:ℝ) R)) (credit : S9AbelGram.loss C a b ≤ loss) :
    base-(loss:ℝ) ≤ gram (gramSupport (R:ℝ) C) := by
  by_contra! gap
  have strict : gram (gramSupport (R:ℝ) C)+(loss:ℝ) < base := by linarith only [gap]
  obtain ⟨v,hAbove,hBelow⟩ := exists_rat_btwn strict
  have realBound := S9AbelGram.globalCertifiedLog pe R C a b v cp cr seven order low up (hBelow.le.trans known)
  rw [Rat.cast_sub] at realBound
  have adjustment := (Rat.cast_le (K:=ℝ)).mpr credit
  linarith only [realBound,hAbove,adjustment]

theorem rateWindow {b E L H s : ℝ} (lp : 0 < L) (low : L ≤ E) (high : E ≤ H) :
    (s+min (b/L) (b/H))*E ≤ s*E+b := by
  have ep:=lp.trans_le low
  have hp:=ep.trans_le high
  have le : min (b/L) (b/H) ≤ b/E := by
    by_cases pos : 0 ≤ b
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left pos ep high)
    · have z := div_le_div_of_nonneg_left (neg_nonneg.mpr (le_of_not_ge pos)) lp low
      rw [neg_div,neg_div,neg_le_neg_iff] at z
      exact (min_le_left _ _).trans z
  have h := (le_div_iff₀ ep).mp le
  linarith only [h]

theorem normalized {G E L corr : ℝ} (gp : 0 < G) (lp : 0 < L) (low : L ≤ E) (cp : 0 ≤ corr) :
    E/(G*E)+corr*E/(G*E)^2 ≤ 1/G+corr/(L*G^2) := by
  have ep:=lp.trans_le low
  calc _ = 1/G+corr/(E*G^2) := by field_simp [ep.ne',gp.ne'] <;> ring
       _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left cp (mul_pos lp (pow_pos gp _)) (mul_le_mul_of_nonneg_right low (sq_nonneg _))) _

theorem upperRateWindow {b E L H s : ℝ} (lp : 0 < L) (low : L ≤ E) (high : E ≤ H) :
    s*E+b ≤ (s+max (b/L) (b/H))*E := by
  have ep:=lp.trans_le low
  have bound : b/E ≤ max (b/L) (b/H) := by
    by_cases pos : 0 ≤ b
    · exact (div_le_div_of_nonneg_left pos lp low).trans (le_max_left _ _)
    · have z := div_le_div_of_nonneg_left (neg_nonneg.mpr (le_of_not_ge pos)) ep high
      rw [neg_div,neg_div,neg_le_neg_iff] at z
      exact z.trans (le_max_right _ _)
  have h := (div_le_iff₀ ep).mp bound
  linarith only [h]

#print axioms restrictGram
#print axioms rateWindow
#print axioms normalized
end ClosedCusp.MovingMix

-- MovingMixed
namespace ClosedCusp.MovingMix
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G25 H25 K2.PhaseSquareA MovingRadius
set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option Elab.async false

structure Cert where
  moving : MovingRadius.Cert
  alpha : ℚ
  small : SecondaryGram.Quote
  walk : ℕ
  cut : ℕ
  cutLo : ℚ
  cutHi : ℚ
  loss : ℚ
  deriving Repr

def beta (w : Cert) : ℚ := MovingGram.band w.moving.m-w.loss
def bonus (w : Cert) : ℚ := scaleLo w.moving-1/(w.moving.m:ℚ)+beta w
def signedRate (w : Cert) (r : BandRow) (e : AbelStep) : ℚ :=
  let a:=scaleHi w.moving+beta w
  slope1 r e+max (a/ell0 r) (a/ellH r (r.hi.getD r.lo))
def gramRate (w : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : ℚ :=
  slope0 r e+min (bonus w/ell0 r) (bonus w/ellH r H)
def primeTop (w : Cert) (r : BandRow) (e : AbelStep) : ℚ :=
  if w.cut=0 then MovingRadius.top w.moving r e else w.cutHi/ell0 r
def lineA (w : Cert) (r : BandRow) (e : AbelStep) : ℚ :=
  1-ratio w.moving+ratio w.moving*((beta w-37/25)/(signedRate w r e*ell0 r))
def lineB (w : Cert) (r : BandRow) (e : AbelStep) : ℚ := ratio w.moving/signedRate w r e
def crossCost (w : Cert) (r : BandRow) : ℚ :=
  2*w.alpha*((expPoint 16 (2*w.moving.c)).hi*w.small.radius/w.moving.m)/(1-r.delta)
def charge (w : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : ℚ :=
  let t:=gramRate w r H e
  amplitude r e*((1-w.alpha^2)*(1/t+correction w.moving r/(ell0 r*t^2))+
    w.alpha^2*ellH r H/w.small.floor+crossCost w r*ellH r H)
def cutCheck (w : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : Bool :=
  if w.cut=0 then decide (w.loss=0) else
    decide (1 < w.cut ∧ w.small.radius ≤ w.cut ∧ w.cut ≤ w.moving.m ∧ 7 ≤ w.cutLo ∧
      w.cutLo ≤ rawHi w.moving r H e ∧ 0 ≤ w.cutHi ∧
      S8FastLog.lower w.cut w.cutLo ∧ S8FastLog.upper w.cut w.cutHi ∧
      S9AbelGram.loss w.cut w.cutLo (rawHi w.moving r H e) ≤ w.loss)
def check (w : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : Bool :=
  let v:=w.moving
  geometryCheck r H e && cutCheck w r H e && S8SmallGram.check w.small v.base w.walk &&
  decide (500 ≤ v.m ∧ 2 ≤ v.base ∧ 2 ≤ w.small.radius ∧ w.small.cut=w.small.radius ∧
    w.small.radius ≤ v.base ∧ w.small.radius ≤ v.m ∧ 0 ≤ w.alpha ∧ w.alpha ≤ 1 ∧
    0 < slope0 r e ∧ 0 ≤ slope1 r e ∧ 0 ≤ scaleHi v ∧ beta w ≤ 37/25 ∧
    S8FastLog.lower v.base (37/25-beta w) ∧ 0 < signedRate w r e ∧ 0 < gramRate w r H e ∧
    0 ≤ correction v r ∧ 0 ≤ crossCost w r ∧ primeTop w r e ≤ e.lo ∧ 2*primeTop w r e+e.hi ≤ 1 ∧
    charge w r H e ≤ e.height) &&
  decide ((v.m:ℚ) ≤ (expPoint 16 (rawLo v r e)).lo ∧
    (expPoint 16 (rawHi v r H e)).hi+1 ≤ (10000:ℚ)^(v.k+1) ∧
    (v.base:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo) &&
  BernsteinPanels.check (w.alpha+(1-w.alpha)*lineA w r e) ((1-w.alpha)*lineB w r e) 1
    (curvature r) r.V (amplitude r e) 13 r.a (primeTop w r e)

theorem cutBound (pe : LegendreInputs.PrimeEstimates) (w : Cert) (r : BandRow) (H : ℚ) (e : AbelStep)
    (R : ℕ) (current : ℝ) (left : 0 < (ell0 r:ℝ)) (low : (ell0 r:ℝ) ≤ current)
    (m500 : 500 ≤ w.moving.m) (small : w.small.radius ≤ w.moving.m) (mR : w.moving.m ≤ R)
    (logR : Real.log R ≤ (rawHi w.moving r H e:ℝ)) (topR : Real.log R ≤ (MovingRadius.top w.moving r e:ℝ)*current)
    (c : cutCheck w r H e=true) :
    let P:=if w.cut=0 then R else w.cut
    1 < P ∧ w.small.radius ≤ P ∧ Real.log R+(beta w:ℝ) ≤ gram (gramSupport (R:ℝ) P) ∧
      Real.log P ≤ (primeTop w r e:ℝ)*current := by
  have full:=MovingGram.floor m500 mR
  by_cases h : w.cut=0
  · have zero : w.loss=0 := by simpa [cutCheck,h] using c
    simpa [h,beta,zero,primeTop] using And.intro (show 1 < R by omega) (And.intro (small.trans mR) (And.intro full topR))
  · simp only [if_neg h]
    simp only [cutCheck,if_neg h,decide_eq_true_eq] at c
    obtain ⟨cp,sub,cm,seven,order,up0,loglo,loghi,loss⟩ := c
    have lb:=S8FastLog.lower_sound (by omega : 0 < w.cut) loglo
    have ub:=S8FastLog.upper_sound (by omega : 0 < w.cut) loghi
    have restricted:=restrictGram pe R w.cut w.cutLo (rawHi w.moving r H e) w.loss _ cp (cm.trans mR) seven order lb logR full loss
    refine ⟨cp,sub,?_,?_⟩
    · dsimp [beta];push_cast;linarith only [restricted]
    · rw [primeTop,if_neg h,Rat.cast_div]
      calc _ ≤ (w.cutHi:ℝ) := ub
           _ = ((w.cutHi:ℝ)/(ell0 r:ℝ))*(ell0 r:ℝ) := (div_mul_cancel₀ _ left.ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_left low (div_nonneg (Rat.cast_nonneg.mpr up0) left.le)

theorem crossBound (w : Cert) (r : BandRow) (m : 0 < w.moving.m) (al : 0 ≤ (w.alpha:ℝ)) (unit : 0 < 1-(r.delta:ℝ)) :
    2*(w.alpha:ℝ)*((Real.exp (w.moving.c:ℝ))^2*w.small.radius/(w.moving.m:ℝ))/(1-r.delta) ≤ (crossCost w r:ℝ) := by
  have hi := (expPoint_sound 16 (2*w.moving.c)).2
  have p : (Real.exp (w.moving.c:ℝ))^2 ≤ ((expPoint 16 (2*w.moving.c)).hi:ℝ) := by
    rw [sq,←Real.exp_add];convert hi using 1 <;> push_cast <;> ring
  dsimp [crossCost];push_cast;gcongr

#print axioms cutBound
#print axioms crossBound
end ClosedCusp.MovingMix

-- MovingMixedCellPiece
namespace ClosedCusp.MovingMix
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G25 H25 K2.PhaseSquareA MovingRadius
set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option Elab.async false

theorem cell (pe : LegendreInputs.PrimeEstimates) (w : MovingMix.Cert) (r : BandRow) (H : ℚ)
    (e : AbelStep) (hH : r.hi=some H) (ok : MovingMix.check w r H e=true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) : singletonPaid r n e := by
  simp only [MovingMix.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨geo,cutCheck⟩,smallCheck⟩,cond⟩,exps⟩,panels⟩ := ok
  obtain ⟨m500,base2,d2,same,dBase,dm,a0,a1,sl0,sl1,sp,betamax,axis,gpos,gpRate,cp,tp0,cutQ,cutS,spent⟩ := cond
  obtain ⟨anchor,fits,zbase⟩ := exps
  obtain ⟨_,_,smallPos,smallGram⟩ := S8SmallGram.sound pe smallCheck
  rw [same] at smallGram
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he,_,_,_,curv,kpos⟩ := geo
  let v:=w.moving
  change 500 ≤ v.m at m500
  change 2 ≤ v.base at base2
  change 0 ≤ scaleHi v at sp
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
  have startHi : slope1 r e ≤ MovingRadius.top v r e ∧ scaleHi v ≤ (MovingRadius.top v r e-slope1 r e)*ell0 r := by
    simp [MovingRadius.top,sp,div_mul_cancel₀ _ p.ne',div_nonneg sp p.le]
  let safe:=slope1 r e+max 0 (scaleHi v+beta w)/ell0 r
  have startG : slope1 r e ≤ safe ∧ scaleHi v+beta w ≤ (safe-slope1 r e)*ell0 r := by
    simp [safe,v,div_mul_cancel₀ _ p.ne',div_nonneg (le_max_left _ _) p.le]
  obtain ⟨rm,logTop,topR,_,lowR⟩ :=
    window (c:=(v.c:ℝ)) (m:=v.m) (E:=E) (E0:=(ell0 r:ℝ)) (EH:=(ellH r H:ℝ))
      (tau:=(r.tau:ℝ)) (beta:=(beta w:ℝ)) (top:=(MovingRadius.top v r e:ℝ))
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
  obtain ⟨cp2,subC,whole,topP⟩ := cutBound pe w r H e R E e0 eL m500 dm mr logTop topR cutCheck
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
  apply MovingMix.physical pe r n q R P w.small.radius hn ⟨primeq,qz,qy⟩ hk delta large
    (by omega) (dm.trans mr) subC ⟨Nat.cast_pos.mpr (by omega),cutoff rfl ep.le (by omega) primeq.pos ql qh topP
      (by exact_mod_cast cutQ) (by exact_mod_cast cutS)⟩
    w.alpha (amplitude r e) E (ellH r H) ((gramRate w r H e:ℝ)*E) w.small.floor (Real.exp (v.c:ℝ))
    v.m (correction v r) (Q7.phaseConst v.k v.m) (1/(gramRate w r H e:ℝ)+(correction v r:ℝ)/((ell0 r:ℝ)*(gramRate w r H e:ℝ)^2))
    (crossCost w r) e.height (Rat.cast_nonneg.mpr a0) (by exact_mod_cast a1) (Rat.cast_nonneg.mpr kpos.le) (amp rfl ep ql he curv)
    ep eH rfl (mul_pos (Rat.cast_pos.mpr gpRate) ep) (late.trans whole) (Rat.cast_pos.mpr smallPos) smallGram
    (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr mr) (Real.exp_pos _).le rfl ph (Rat.cast_nonneg.mpr cp)
    (correction_ok v r delta.1 (by linarith only [delta.2]) phpos) (Rat.cast_nonneg.mpr tp0)
    (crossBound w r (by omega) (Rat.cast_nonneg.mpr a0) one) (normalized (Rat.cast_pos.mpr gpRate) e0 eL (Rat.cast_nonneg.mpr cp))
  · apply signs (A:=lineA w r e) (B:=lineB w r e) (lo:=r.a) (hi:=primeTop w r e) (base:=(v.base:ℝ)) (rho:=(ratio v:ℝ))
      rfl e0 eL (Rat.cast_pos.mpr gpos) (by exact_mod_cast large) rawPos whole gR topP le_rfl (by linarith) bz
      (Nat.cast_le.mpr dBase) (by exact_mod_cast a1)
    · rw [fr];exact (le_div_iff₀ bp).mpr (by linarith)
    · rw [fr,div_mul_cancel₀ _ bp.ne']
    · rw [show (1.48:ℝ)=37/25 by norm_num]
      simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr betamax)
    · have b:=S8FastLog.lower_sound (by omega : 0 < v.base) axis
      push_cast at b
      rw [show (1.48:ℝ)=37/25 by norm_num]
      exact b
    · rw [show (1.48:ℝ)=37/25 by norm_num];simp [lineA,v]
    · simp [lineB,v]
    · exact panels
  · have h:=(Rat.cast_le (K:=ℝ)).mpr spent
    simpa [charge,v] using h

theorem job (pe : LegendreInputs.PrimeEstimates) (w : MovingMix.Cert) (r : BandRow) (j : BlockJob)
    (e : AbelStep) (H : ℚ) (hh : r.hi=some H) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (ok : MovingMix.check w r H e=true) : PrimeHeightJob r j e := by
  intro n hn hc q hq hs
  have hk := (G21.band_geometry r n hn hc geo degree).1
  have paid := MovingMix.cell pe w r H e hh ok n hn hc hk (by
    intro v hp
    have a : r.cut n r.a ≤ r.cut n e.lo := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast lo)
    have b : r.cut n e.hi ≤ r.cut n r.U := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast up)
    exact ⟨a.trans hp.2,((G22.mem_primesLT_iff.mp hp.1).2).trans_le b⟩)
  rw [point]
  simpa only [OuterKernel.remainderAt,add_zero] using paid q hq hs

#print axioms cell
#print axioms job

inductive Tree where
  | leaf (w : MovingMix.Cert)
  | split (left right : Tree)

def verify : Tree → BandRow → ℚ → AbelStep → Bool
  | .leaf w,r,H,e => MovingMix.check w r H e
  | .split a b,r,H,e =>
    let m:=(r.lo+H)/2
    verify a (restrictWindow r r.lo m) m e && verify b (restrictWindow r m H) H e

theorem treeSound (pe : LegendreInputs.PrimeEstimates) (t : Tree) {r : BandRow} {e : AbelStep} {H : ℚ}
    (hh : r.hi=some H) (ok : verify t r H e=true) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (hk : (r.kernel n).Valid) (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r H with
  | leaf w => exact MovingMix.cell pe w r H e hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [verify,Bool.and_eq_true] at ok
    let m:=(r.lo+H)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r:=restrictWindow r r.lo m) rfl ok.1 ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r:=restrictWindow r m H) rfl ok.2 ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 H (by simp [hh])⟩ hk domain

theorem treeJob (pe : LegendreInputs.PrimeEstimates) (t : Tree) (r : BandRow) (j : BlockJob)
    (e : AbelStep) (H : ℚ) (hh : r.hi=some H) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (ok : verify t r H e=true) : PrimeHeightJob r j e := by
  intro n hn hc q hq hs
  have hk := (G21.band_geometry r n hn hc geo degree).1
  have paid := treeSound pe t hh ok n hn hc hk (by
    intro v hp
    have a : r.cut n r.a ≤ r.cut n e.lo := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast lo)
    have b : r.cut n e.hi ≤ r.cut n r.U := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast up)
    exact ⟨a.trans hp.2,((G22.mem_primesLT_iff.mp hp.1).2).trans_le b⟩)
  rw [point]
  simpa only [OuterKernel.remainderAt,add_zero] using paid q hq hs

#print axioms treeJob
end ClosedCusp.MovingMix
