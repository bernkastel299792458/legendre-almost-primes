import MixedCell
import SmoothPrices.RealGram
import LegendreP2.Proofs.K3.GramK3
import LegendreP2.Proofs.Q7.PairPrice
import MixedZero
import Mathlib.Analysis.Complex.ExponentialBounds
import BernsteinPanels
import S9High.OpenRates
import LegendreP2.Proofs.K2.PhaseQuote
import LegendreP2.Proofs.G21.Band

-- MovingGram
namespace ClosedCusp.MovingGram
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxHeartbeats 0

/-- Uniform additive Gram floors on nested bands, valid between the tabulated exact anchors. -/
def band (m : ℕ) : ℚ :=
  if 5000000 ≤ m then 3319/2500 else if 2000000 ≤ m then 1659/1250
  else if 1000000 ≤ m then 6633/5000 else if 500000 ≤ m then 53/40
  else if 100000 ≤ m then 131/100 else if 20000 ≤ m then 13/10
  else if 10000 ≤ m then 129/100 else if 5000 ≤ m then 51/40 else 122/100

theorem monotone {m R : ℕ} (h : m ≤ R) : band m ≤ band R := by
  unfold band
  split_ifs <;> norm_num <;> omega

theorem floor {m R : ℕ} (hm : 500 ≤ m) (hr : m ≤ R) :
    Real.log R+(band m:ℝ) ≤ gram (gramSupport (R:ℝ) R) := by
  have mR : (band m:ℝ) ≤ band R := by exact_mod_cast monotone hr
  apply (add_le_add_right mR _).trans
  by_cases high : 500000 ≤ R
  · have eq : band R=K3.GramK3.bonus3 R := by
      unfold band K3.GramK3.bonus3
      split_ifs <;> first | rfl | omega
    rw [eq]
    exact K3.GramK3.gramBound3 R (by omega)
  by_cases mid : 5000 ≤ R
  · have eq : band R=K2.GramBandA.bonus R := by
      unfold band K2.GramBandA.bonus
      split_ifs <;> first | rfl | omega
    rw [eq]
    exact K2.GramBandA.gramBound R mid
  have eq : band R=122/100 := by unfold band;split_ifs <;> first | rfl | omega
  rw [eq]
  convert K1Next.SmoothPrices.RealGram.floor500 R (by exact_mod_cast (le_trans hm hr)) using 1 <;> norm_num

#print axioms floor
end ClosedCusp.MovingGram

-- MovingRadius
namespace ClosedCusp.MovingRadius
open LegendreP2.Skeleton LegendreP2.Proofs G25 Q5 H25

/-- The two terms of the normalized square fee have a common increasing envelope. -/
theorem fee_mono {rate bonus corr x y : ℝ} (ra : 0 < rate) (bo : 0 < bonus)
    (co : 0 ≤ corr) (small : corr ≤ bonus) (xp : 0 ≤ x) (xy : x ≤ y) :
    x/(rate*x+bonus)+corr*x/(rate*x+bonus)^2 ≤ 
    y/(rate*y+bonus)+corr*y/(rate*y+bonus)^2 := by
  have xp' : 0 < rate*x+bonus := by positivity
  have yp' : 0 < rate*y+bonus := by linarith [mul_le_mul_of_nonneg_left xy ra.le]
  have denom : rate*x+bonus ≤ rate*y+bonus := by linarith [mul_le_mul_of_nonneg_left xy ra.le]
  have one := div_le_div_of_nonneg_left (sub_nonneg.mpr small) xp' denom
  have two := div_le_div_of_nonneg_left (mul_nonneg bo.le co) (pow_pos xp' 2)
    (pow_le_pow_left₀ xp'.le denom 2)
  have eqn (z : ℝ) (nz : 0 < rate*z+bonus) :
      rate*(z/(rate*z+bonus)+corr*z/(rate*z+bonus)^2) =
      1-(bonus-corr)/(rate*z+bonus)-bonus*corr/(rate*z+bonus)^2 := by
    field_simp [nz.ne'];ring
  apply (mul_le_mul_iff_right₀ ra).mp
  rw [eqn x xp',eqn y yp']
  linarith

/-- An integer witness adapts to the actual quotient without increasing the leading error. -/
noncomputable def radius (scale u : ℝ) : ℕ := ⌊scale / Real.sqrt u⌋₊

theorem fourth (scale u : ℝ) (sp : 0 ≤ scale) (up : 0 < u) :
    u^2*(radius scale u:ℝ)^4 ≤ scale^4 := by
  have root : 0 < Real.sqrt u := Real.sqrt_pos.mpr up
  have rr : (radius scale u:ℝ) ≤ scale / Real.sqrt u := Nat.floor_le (div_nonneg sp root.le)
  have quad := pow_le_pow_left₀ (Nat.cast_nonneg _) rr 4
  have swap : u^2=(Real.sqrt u)^4 := by rw [show (Real.sqrt u)^4=((Real.sqrt u)^2)^2 by ring,Real.sq_sqrt up.le]
  calc u^2*(radius scale u:ℝ)^4 ≤ u^2*(scale/Real.sqrt u)^4 := mul_le_mul_of_nonneg_left quad (sq_nonneg _)
       _ = scale^4 := by rw [swap,div_pow];field_simp [root.ne']

/-- Rounding down an arbitrary positive real radius loses at most one reciprocal scale in log Gram. -/
theorem log_floor {x : ℝ} {m : ℕ} (two : 2 ≤ m) (lb : (m:ℝ) ≤ x) :
    Real.log x - 1/(m:ℝ) ≤ Real.log (⌊x⌋₊:ℝ) := by
  have m0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have f : m ≤ ⌊x⌋₊ := Nat.le_floor lb
  have f' : (m:ℝ) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast f
  have p := lt_of_lt_of_le m0 f'
  have xp := lt_of_lt_of_le m0 lb
  have near := Nat.lt_floor_add_one x
  have bound := Real.log_le_sub_one_of_pos (div_pos xp p)
  rw [Real.log_div xp.ne' p.ne'] at bound
  have dist : x/(⌊x⌋₊:ℝ)-1 ≤ 1/(⌊x⌋₊:ℝ) := by
    apply (le_div_iff₀ p).mpr
    rw [sub_mul,div_mul_cancel₀ _ p.ne',one_mul]
    linarith
  have thin := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) m0 f'
  linarith

/-- The signed singleton lower bound can be expressed in normalized log coordinates
using one upper bound for the moving Gram denominator. -/
theorem signed_normal {g r beta Z e d hi rho s : ℝ}
    (gp : 0 < g) (rp : 0 < r+beta) (ep : 0 < e) (hp : 0 < hi) (rho0 : 0 ≤ rho)
    (gr : r+beta ≤ g) (range : r+beta ≤ hi*e)
    (numer : 0 ≤ Z+beta-d) (remaining : 0 ≤ r+d-Z)
    (start : 1-rho*((r+d-Z)/g) ≤ s) :
    1-rho+rho*((Z+beta-d)/(hi*e)) ≤ s := by
  have dim := div_le_div_of_nonneg_left numer rp range
  have sm := div_le_div_of_nonneg_left remaining rp gr
  have eqn : 1-rho*((r+d-Z)/(r+beta))=1-rho+rho*((Z+beta-d)/(r+beta)) := by
    field_simp [rp.ne'];ring
  have := mul_le_mul_of_nonneg_left dim rho0
  have := mul_le_mul_of_nonneg_left sm rho0
  linarith

/-- A single normalized price applies throughout a closed n-window if the quotient-adapted
radius satisfies the Gram floor and singleton sign. Every term below is charged at its
actual n and q, and the only height comparison uses the right endpoint. -/
theorem physical (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n q R : ℕ)
    (hn : 0 < n) (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y)
    (hk : (r.kernel n).Valid) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (hr : 1 < R) (cut : 0 < (R:ℝ) ∧ (R:ℝ) ≤ (r.kernel n).cut q)
    (scale u E H rate bonus corr Pc K h : ℝ)
    (scale0 : 0 ≤ scale) (up : 0 < u) (quot : (q:ℝ)/(2*n)=u) (rad : R=radius scale u)
    (eqE : (r.tau:ℝ)*logX n=E) (ep : 0 < E) (eH : E ≤ H)
    (rp : 0 < rate) (bp : 0 < bonus) (co : 0 ≤ corr) (small : corr ≤ bonus)
    (kp : 0 ≤ K) (amplitude : (r.kernel n).W-(r.kernel n).w q ≤ K)
    (gramFloor : rate*E+bonus ≤ gram (gramSupport (R:ℝ) R))
    (phaseCap : (Q5.PhaseUniform.phaseCostU R:ℝ) ≤ Pc)
    (phaseBill : Pc*scale^4 ≤ corr*(4*(r.delta:ℝ)*(1-r.delta)))
    (empty : ∀ p∈G25.pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q,
      (r.kernel n).w p ≤ K*(1+S8Mixed.blend (gramSupport (R:ℝ) R) (gramSupport (R:ℝ) R) 0 p)^2)
    (budget : K*(H/(rate*H+bonus)+corr*H/(rate*H+bonus)^2) ≤ h) :
    outerCharge r n q ≤ r.unitMass n*h/q := by
  let g:=rate*E+bonus
  have gp : 0 < g := by dsimp [g];positivity
  have den : 0 < 1-(r.delta:ℝ) := by linarith [hd.2]
  have shape : u^2*(R:ℝ)^4 ≤ scale^4 := rad ▸ fourth scale u scale0 up
  have ph : 0 ≤ (Q5.PhaseUniform.phaseCostU R:ℝ) := by
    exact_mod_cast Q5.PhaseUniform.phaseCostU_nonneg R
  have caps : u^2*((Q5.PhaseUniform.phaseCostU R:ℝ)*(R:ℝ)^4) ≤ 
      corr*(4*(r.delta:ℝ)*(1-r.delta)) := by
    calc _ = (Q5.PhaseUniform.phaseCostU R:ℝ)*(u^2*(R:ℝ)^4) := by ring
         _ ≤ Pc*scale^4 := mul_le_mul phaseCap shape (by positivity) (ph.trans phaseCap)
         _ ≤ _ := phaseBill
  have dd : 0 < 4*(r.delta:ℝ)*(1-r.delta) := mul_pos (mul_pos (by norm_num) hd.1) den
  have cost : u^2*((Q5.PhaseUniform.phaseCostU R:ℝ)*(R:ℝ)^4/g^2/(4*r.delta))/(1-r.delta)
 ≤ corr/g^2 := by
    calc _ = (u^2*((Q5.PhaseUniform.phaseCostU R:ℝ)*(R:ℝ)^4)/(4*r.delta*(1-r.delta)))/g^2 := by
             field_simp [gp.ne',hd.1.ne',den.ne'] <;> ring
         _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ dd).mpr caps) (sq_nonneg _)
  apply S8Mixed.mixed_empty pe r n q R R R R hn hq hk hd hr hr le_rfl le_rfl cut
    0 K u g g E h (by norm_num) (by norm_num) kp amplitude gp gramFloor gp gramFloor
    (by rwa [eqE]) eqE.le quot.le empty
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_div, add_zero, zero_mul, mul_zero, one_pow, one_mul, zero_add]
  calc K*E*(1/g+u^2*((Q5.PhaseUniform.phaseCostU R:ℝ)*(R:ℝ)^4/g^2/(4*r.delta))/(1-r.delta))
 ≤ K*E*(1/g+corr/g^2) := mul_le_mul_of_nonneg_left (add_le_add_right cost _) (mul_nonneg kp ep.le)
       _ = K*(E/g+corr*E/g^2) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left (fee_mono rp bp co small ep.le eH) kp).trans budget

#print axioms fee_mono
#print axioms fourth
#print axioms log_floor
#print axioms signed_normal
#print axioms physical
end ClosedCusp.MovingRadius

-- MovingCoordinates
namespace ClosedCusp.MovingRadius
open LegendreP2.Skeleton LegendreP2.Proofs G25 H25

theorem quotient_log {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    Real.log ((q:ℝ)/(2*n))=Real.log q-Real.log 2-logX n/2 := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  rw [Real.log_div qp.ne' (by positivity),Real.log_mul (by norm_num) np.ne']
  unfold logX
  rw [Real.log_pow]
  ring

theorem real_radius_log {u : ℝ} (c : ℝ) (up : 0 < u) :
    Real.log (Real.exp c/Real.sqrt u)=c-Real.log u/2 := by
  rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr up).ne',Real.log_exp,Real.log_sqrt up.le]

theorem radius_strip {m n q : ℕ} {c E tau lo hi : ℝ} (m2 : 2 ≤ m) (np : 0 < n) (qp : 0 < q)
    (tp : 0 < tau) (Eeq : E=tau*logX n)
    (lower : lo*E ≤ Real.log q) (upper : Real.log q ≤ hi*E)
    (anchor : (m:ℝ) ≤ Real.exp c/Real.sqrt ((q:ℝ)/(2*n))) :
    (1/(4*tau)-hi/2)*E+(c+Real.log 2/2)-1/(m:ℝ) ≤ 
      Real.log (radius (Real.exp c) ((q:ℝ)/(2*n)):ℝ) ∧
    Real.log (radius (Real.exp c) ((q:ℝ)/(2*n)):ℝ) ≤ 
      (1/(4*tau)-lo/2)*E+(c+Real.log 2/2) := by
  let u:ℝ := (q:ℝ)/(2*n)
  have up : 0 < u := by dsimp [u];positivity
  have expr := real_radius_log c up
  have logu : Real.log u=Real.log q-Real.log 2-logX n/2 := quotient_log np qp
  have Rmin : m ≤ radius (Real.exp c) u := Nat.le_floor anchor
  have Rpos : 0 < (radius (Real.exp c) u:ℝ) := by
    exact_mod_cast (show 0 < radius (Real.exp c) u by omega)
  have below := Real.log_le_log Rpos (Nat.floor_le (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) :
    (radius (Real.exp c) u:ℝ) ≤ Real.exp c/Real.sqrt u)
  have above := log_floor m2 anchor
  change Real.log (Real.exp c/Real.sqrt u)-1/(m:ℝ) ≤ Real.log (radius (Real.exp c) u:ℝ) at above
  have ax : 1/(4*tau)*E=logX n/4 := by rw [Eeq];field_simp [tp.ne'] <;> ring
  constructor
  · apply le_trans _ above
    rw [expr,logu]
    linarith only [upper,ax]
  · apply below.trans
    rw [expr,logu]
    linarith only [lower,ax]

/-- A certified band minimum and one bound for the normalized radius furnish a Gram price
throughout the interval. -/
theorem gram_floor {m R : ℕ} {E H slope bonus z : ℝ} (m500 : 500 ≤ m) (mR : m ≤ R)
    (eH : E ≤ H) (positive : 0 ≤ bonus) (hp : 0 < H)
    (actual : slope*E+z ≤ Real.log R) (reserve : bonus ≤ z+(MovingGram.band m:ℝ)) :
    (slope+bonus/H)*E ≤ gram (gramSupport (R:ℝ) R) := by
  have small := mul_le_mul_of_nonneg_left eH (div_nonneg positive hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at small
  apply le_trans _ (MovingGram.floor m500 mR)
  nlinarith only [small,actual,reserve]

#print axioms quotient_log
#print axioms radius_strip
#print axioms gram_floor
end ClosedCusp.MovingRadius

-- MovingDomain
namespace ClosedCusp.MovingRadius
open LegendreP2.Skeleton LegendreP2.Proofs G25

/-- The unfloored log-radius varies between two affine functions of the same true scale E. -/
theorem raw_strip {n q : ℕ} {c E tau lo hi : ℝ} (np : 0 < n) (qp : 0 < q)
    (tp : 0 < tau) (ee : E=tau*logX n)
    (qlo : lo*E ≤ Real.log q) (qhi : Real.log q ≤ hi*E) :
    let X := Real.exp c/Real.sqrt ((q:ℝ)/(2*n))
    (1/(4*tau)-hi/2)*E + (c+Real.log 2/2) ≤ Real.log X ∧
    Real.log X ≤ (1/(4*tau)-lo/2)*E + (c+Real.log 2/2) := by
  have up : 0 < (q:ℝ)/(2*n) := by positivity
  have coord := real_radius_log c up
  rw [quotient_log np qp] at coord
  have eq : 1/(4*tau)*E=logX n/4 := by rw [ee];field_simp [tp.ne'] <;> ring
  dsimp only
  constructor <;> linarith only [coord,qlo,qhi,eq]

/-- One normalized log enclosure enforces both restrictions in the actual Greaves cutoff. -/
theorem cutoff {r : BandRow} {n q R : ℕ} {E lo hi top : ℝ}
    (eqE : (r.tau:ℝ)*logX n=E) (ep : 0 ≤ E) (rp : 0 < R) (qp : 0 < q)
    (qlo : lo*E ≤ Real.log q) (qhi : Real.log q ≤ hi*E)
    (rlog : Real.log R ≤ top*E) (left : top ≤ lo) (right : 2*top+hi ≤ 1) :
    (R:ℝ) ≤ (r.kernel n).cut q := by
  have rpos : 0 < (R:ℝ) := Nat.cast_pos.mpr rp
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  apply le_max_of_le_right
  refine le_min ((Real.log_le_log_iff rpos qpos).mp <| rlog.trans
    ((mul_le_mul_of_nonneg_right left ep).trans qlo)) ?_
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ qpos).mpr
  change (R:ℝ)^2*q ≤ Real.exp ((r.tau:ℝ)*logX n)
  rw [eqE,←Real.log_le_iff_le_exp (by positivity : 0 < (R:ℝ)^2*q),
    Real.log_mul (pow_ne_zero 2 rpos.ne') qpos.ne',Real.log_pow]
  have bound:=mul_le_mul_of_nonneg_right right ep
  push_cast
  nlinarith only [bound,rlog,qhi]

/-- Integer witnesses remove the ceiling in the existing Q7 uniform phase theorem. -/
theorem phase {R m : ℕ} (k : ℕ) (mp : 1 ≤ m) (mr : m ≤ R)
    (top : (R:ℝ)+1 ≤ (10000:ℝ)^(k+1)) :
    (Q5.PhaseUniform.phaseCostU R:ℝ) ≤ (Q7.phaseConst k m:ℝ) := by
  have pr : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have result:=Q7.phase_ceil_le (R:ℝ) k m mp (by exact_mod_cast mr) top
  simp only [Nat.ceil_natCast] at result
  exact (mul_le_mul_iff_left₀ (pow_pos pr 4)).mp result

#print axioms raw_strip
#print axioms cutoff
#print axioms phase
end ClosedCusp.MovingRadius

-- MovingSingleton
namespace ClosedCusp.MovingRadius
open LegendreP2.Skeleton LegendreP2.Proofs G25 H25 K2.PhaseSquareA Finset

theorem cellLogs (r : BandRow) (n q : ℕ) (e : AbelStep) (mem : InCell r n e q) :
    (e.lo:ℝ)*((r.tau:ℝ)*logX n) ≤ Real.log q ∧
    Real.log q ≤ (e.hi:ℝ)*((r.tau:ℝ)*logX n) := by
  have pm := Nat.mem_primesBelow.mp (show q∈Nat.primesBelow _ from mem.1)
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr pm.2.pos
  have lb := mem.2
  have ub : (q:ℝ) < r.cut n e.hi := Nat.lt_ceil.mp pm.1
  rw [cut_exponential] at lb ub
  constructor
  · simpa [mul_comm] using (Real.le_log_iff_exp_le qp).mpr lb
  · simpa [mul_comm] using (Real.log_le_iff_le_exp qp).mpr ub.le

theorem affineFloor {A B E E0 g beta d rho Z : ℝ} (ep : 0 < E0) (e : E0 ≤ E)
    (gp : 0 < g) (positive : 0 ≤ rho) (zp : 0 ≤ Z) (bd : beta ≤ d)
    (capA : A ≤ 1-rho+rho*((beta-d)/(g*E0))) (capB : B ≤ rho/g) :
    A+B*(Z/E) ≤ 1-rho+rho*((Z+beta-d)/(g*E)) := by
  have epos:=lt_of_lt_of_le ep e
  have sm := div_le_div_of_nonneg_left (sub_nonneg.mpr bd) (mul_pos gp ep) (mul_le_mul_of_nonneg_left e gp.le)
  have adjust : (beta-d)/(g*E0) ≤ (beta-d)/(g*E) := by
    simpa only [←neg_div,neg_sub] using neg_le_neg sm
  have mul := mul_le_mul_of_nonneg_left adjust positive
  have zpos:=div_nonneg zp epos.le
  have left:=mul_le_mul_of_nonneg_right capB zpos
  have split : rho*((Z+beta-d)/(g*E))=rho*((beta-d)/(g*E))+(rho/g)*(Z/E) := by
    field_simp [gp.ne',epos.ne'] <;> ring
  rw [split]
  linarith

/-- One normalized sign certificate absorbs every supported marked prime at every actual n,q. -/
theorem singleton {r : BandRow} {n q R : ℕ} {E E0 rho g beta base : ℝ}
    {A B lo hi K : ℚ} (eqE : (r.tau:ℝ)*logX n=E) (ep : 0 < E0) (e : E0 ≤ E)
    (gp : 0 < g) (hr : 1 < (R:ℝ)) (hp : 0 < Real.log R+beta)
    (gram : Real.log R+beta ≤ gram (gramSupport (R:ℝ) R))
    (upper : Real.log R+beta ≤ g*E) (top : Real.log R ≤ (hi:ℝ)*E)
    (start : (lo:ℝ) ≤ r.a) (bp : 1 < base) (below : base ≤ (r.kernel n).z)
    (rhoOne : 1 ≤ rho) (frac : base ≤ rho*(base-1)) (bd : beta ≤ 1.48)
    (axis : 1.48-beta ≤ Real.log base)
    (ca : (A:ℝ) ≤ 1-rho+rho*((beta-1.48)/(g*E0))) (cb : (B:ℝ) ≤ rho/g)
    (sign : BernsteinPanels.check A B 1 (curvature r) r.V K 13 lo hi=true) :
    ∀ p∈pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q,
      (r.kernel n).w p ≤ K*(1+S8Mixed.blend (gramSupport (R:ℝ) R) (gramSupport (R:ℝ) R) 0 p)^2 := by
  intro p member
  obtain ⟨inS,prime,zp,_⟩ := mem_filter.mp member
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr prime.pos
  have epos:=lt_of_lt_of_le ep e
  have pl:=below.trans zp
  have pR : (p:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp inS).1)
  have logbound := Real.log_le_log ppos pR.le
  have p1 : 1 ≤ (p:ℝ) := (bp.trans_le pl).le
  have lognon := Real.log_nonneg p1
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
    (by linarith : 0 ≤ Real.log p+beta-1.48) (by linarith : 0 ≤ Real.log R+1.48-Real.log p)
    (show 1-rho*((Real.log R+1.48-Real.log p)/(Real.log R+beta)) ≤ 1+selbergCoeff (gramSupport (R:ℝ) R) p by
      convert coeff using 1 <;> ring)
  have cf := (affineFloor ep e gp (by linarith : 0 ≤ rho) lognon bd ca cb).trans sig
  have result:=BernsteinPanels.sound (w:=(r.kernel n).w p) (s:=1+selbergCoeff (gramSupport (R:ℝ) R) p)
    13 sign low high (by simpa using lin) (by simpa using curv) cf
  simpa [S8Mixed.blend,S8Mixed.supported,inS] using result

#print axioms cellLogs
#print axioms affineFloor
#print axioms singleton
end ClosedCusp.MovingRadius

-- MovingWindow
namespace ClosedCusp.MovingRadius
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G25 H25 K2.PhaseSquareA

/-- All conditions of this enclosure are finite rational endpoint checks except for the
actual q strip, supplied uniformly by the enclosing Abel cell. -/
theorem window {tau E E0 EH lo hi c zmin zmax rlo rhi mlog tlog top beta g bonus : ℝ}
    {m n q : ℕ} (np : 0 < n) (qp : 0 < q) (m2 : 2 ≤ m)
    (tp : 0 < tau) (e0 : 0 < E0) (eL : E0 ≤ E) (eH : E ≤ EH)
    (coord : E=tau*logX n) (ql : lo*E ≤ Real.log q) (qh : Real.log q ≤ hi*E)
    (widths : rlo=1/(4*tau)-hi/2 ∧ rhi=1/(4*tau)-lo/2)
    (z : zmin ≤ c+Real.log 2/2 ∧ c+Real.log 2/2 ≤ zmax)
    (rpos : 0 ≤ rlo ∧ 0 ≤ rhi) (ml : mlog ≤ rlo*E0+zmin) (mh : (m:ℝ) ≤ Real.exp mlog)
    (upper : rhi*EH+zmax ≤ tlog)
    (top0 : rhi ≤ top ∧ zmax ≤ (top-rhi)*E0)
    (g0 : rhi ≤ g ∧ zmax+beta ≤ (g-rhi)*E0)
    (bf : bonus ≤ zmin-1/(m:ℝ)+beta) :
    let u:ℝ := (q:ℝ)/(2*n)
    let R:=radius (Real.exp c) u
    m ≤ R ∧ Real.log R ≤ tlog ∧ Real.log R ≤ top*E ∧
    Real.log R+beta ≤ g*E ∧ rlo*E+bonus ≤ Real.log R+beta := by
  let u : ℝ := (q:ℝ)/(2*n)
  let X := Real.exp c/Real.sqrt u
  let R:=radius (Real.exp c) u
  have up : 0 < u := by dsimp [u];positivity
  have xp : 0 < X := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr up)
  obtain ⟨lower,high⟩ := raw_strip (c:=c) np qp tp coord ql qh
  rw [←widths.1] at lower
  rw [←widths.2] at high
  have anchored : mlog ≤ Real.log X := by
    change mlog ≤ Real.log (Real.exp c/Real.sqrt ((q:ℝ)/(2*n)))
    linarith only [ml,z.1,lower,mul_le_mul_of_nonneg_left eL rpos.1]
  have anchor : (m:ℝ) ≤ X := mh.trans ((Real.exp_le_exp.mpr anchored).trans_eq (Real.exp_log xp))
  have rm : m ≤ R := Nat.le_floor anchor
  obtain ⟨floorLo,floorHi⟩ := radius_strip m2 np qp tp coord ql qh anchor
  rw [←widths.1] at floorLo
  rw [←widths.2] at floorHi
  dsimp only
  refine ⟨rm,?_,?_,?_,?_⟩
  · linarith only [floorHi,z.2,upper,mul_le_mul_of_nonneg_left eH rpos.2]
  · nlinarith only [floorHi,z.2,top0.2,
      mul_le_mul_of_nonneg_left eL (sub_nonneg.mpr top0.1)]
  · nlinarith only [floorHi,z.2,g0.2,
      mul_le_mul_of_nonneg_left eL (sub_nonneg.mpr g0.1)]
  · linarith only [floorLo,z.1,bf]

theorem amp {r : BandRow} {n q : ℕ} {E : ℝ} {e : AbelStep}
    (coord : (r.tau:ℝ)*logX n=E) (ep : 0 < E) (ql : (e.lo:ℝ)*E ≤ Real.log q)
    (start : 0 ≤ e.lo) (curve : 0 ≤ curvature r) :
    (r.kernel n).W-(r.kernel n).w q ≤ (amplitude r e:ℝ) := by
  have lob : (e.lo:ℝ) ≤ Real.log q / Real.log (r.kernel n).D := by
    change (e.lo:ℝ) ≤ Real.log q/Real.log (Real.exp ((r.tau:ℝ)*logX n))
    rwa [Real.log_exp,coord,le_div_iff₀ ep]
  dsimp only [amplitude,curvature]
  push_cast
  apply sub_le_sub_left
  apply min_le_min le_rfl (min_le_min (sub_le_sub_right lob _) _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr start) lob 2)
    (by simpa [curvature] using (Rat.cast_nonneg (K:=ℝ)).mpr curve)

#print axioms window
#print axioms amp
end ClosedCusp.MovingRadius

-- MovingCheck
namespace ClosedCusp.MovingRadius
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G25 H25 K2.PhaseSquareA

/-- Three integers and a rational displacement specify a quotient-adapted Selberg square. -/
structure Cert where
  m : ℕ
  k : ℕ
  base : ℕ
  c : ℚ
  deriving Repr

def scaleLo (v : Cert) : ℚ := v.c+6931471803/20000000000
def scaleHi (v : Cert) : ℚ := v.c+6931471808/20000000000
def ell0 (r : BandRow) : ℚ := r.tau*r.lo
def ellH (r : BandRow) (H : ℚ) : ℚ := r.tau*H
def slope0 (r : BandRow) (e : AbelStep) : ℚ := 1/(4*r.tau)-e.hi/2
def slope1 (r : BandRow) (e : AbelStep) : ℚ := 1/(4*r.tau)-e.lo/2
def rawLo (v : Cert) (r : BandRow) (e : AbelStep) : ℚ := slope0 r e * ell0 r + scaleLo v
def rawHi (v : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : ℚ := slope1 r e * ellH r H + scaleHi v
def top (v : Cert) (r : BandRow) (e : AbelStep) : ℚ := slope1 r e + scaleHi v/ell0 r
def gTop (v : Cert) (r : BandRow) (e : AbelStep) : ℚ :=
  slope1 r e + (scaleHi v + MovingGram.band v.m)/ell0 r
def bonus (v : Cert) : ℚ := scaleLo v - 1/(v.m:ℚ) + MovingGram.band v.m
def correction (v : Cert) (r : BandRow) : ℚ :=
  Q7.phaseConst v.k v.m * (expPoint 16 (4*v.c)).hi/(4*r.delta*(1-r.delta))
def ratio (v : Cert) : ℚ := v.base/((v.base:ℚ)-1)
def affineA (v : Cert) (r : BandRow) (e : AbelStep) : ℚ :=
  1-ratio v+ratio v*((MovingGram.band v.m-37/25)/(gTop v r e*ell0 r))
def affineB (v : Cert) (r : BandRow) (e : AbelStep) : ℚ := ratio v/gTop v r e
def fee (v : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : ℚ :=
  let E:=ellH r H
  let G:=slope0 r e*E+bonus v
  amplitude r e*(E/G+correction v r*E/G^2)

def check (v : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r H e &&
  decide (500 ≤ v.m ∧ 2 ≤ v.base ∧ 0 < slope0 r e ∧ 0 ≤ slope1 r e ∧
    0 ≤ scaleHi v ∧ 0 < MovingGram.band v.m ∧ MovingGram.band v.m ≤ 37/25 ∧
    37/25-MovingGram.band v.m ≤ 69/100 ∧ 0 < bonus v ∧ 0 ≤ correction v r ∧
    correction v r ≤ bonus v ∧ top v r e ≤ e.lo ∧ 2*top v r e+e.hi ≤ 1 ∧
    0 < gTop v r e ∧ fee v r H e ≤ e.height) &&
  decide ((v.m:ℚ) ≤ (expPoint 16 (rawLo v r e)).lo ∧
    (expPoint 16 (rawHi v r H e)).hi+1 ≤ (10000:ℚ)^(v.k+1) ∧
    (v.base:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo) &&
  BernsteinPanels.check (affineA v r e) (affineB v r e) 1 (curvature r) r.V
    (amplitude r e) 13 r.a (top v r e)

theorem base_exp {q : ℚ} {n : ℕ} (h : (n:ℚ) ≤ (expPoint 16 q).lo) :
    (n:ℝ) ≤ Real.exp (q:ℝ) := by
  have b:=((Rat.cast_le (K:=ℝ)).mpr h).trans (expPoint_sound 16 q).1
  simpa only [Rat.cast_natCast] using b

theorem raw_upper (v : Cert) (r : BandRow) (H : ℚ) (e : AbelStep) (R : ℕ)
    (rp : 0 < R) (logBound : Real.log R ≤ (rawHi v r H e:ℝ))
    (checked : (expPoint 16 (rawHi v r H e)).hi+1 ≤ (10000:ℚ)^(v.k+1)) :
    (R:ℝ)+1 ≤ (10000:ℝ)^(v.k+1) := by
  have hi:=((Real.log_le_iff_le_exp (Nat.cast_pos.mpr rp)).mp logBound).trans
    (expPoint_sound 16 (rawHi v r H e)).2
  have res := (Rat.cast_le (K:=ℝ)).mpr checked
  push_cast at res
  linarith only [hi,res]

theorem correction_ok (v : Cert) (r : BandRow) (hd : 0 < (r.delta:ℝ))
    (hu : (r.delta:ℝ) < 1) (pc : 0 ≤ (Q7.phaseConst v.k v.m:ℝ)) :
    (Q7.phaseConst v.k v.m:ℝ)*(Real.exp (v.c:ℝ))^4 ≤ 
    (correction v r:ℝ)*(4*(r.delta:ℝ)*(1-r.delta)) := by
  have powexp : (Real.exp (v.c:ℝ))^4=Real.exp ((4*v.c:ℚ):ℝ) := by
    push_cast
    rw [←Real.exp_nat_mul]
    norm_num
  rw [powexp]
  have rhs := mul_le_mul_of_nonneg_left (expPoint_sound 16 (4*v.c)).2 pc
  dsimp [correction]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity : 4*(r.delta:ℝ)*(1-r.delta)≠0)]
  simpa only [Rat.cast_mul,Rat.cast_ofNat] using rhs

end ClosedCusp.MovingRadius

-- MovingPaid
namespace ClosedCusp.MovingRadius
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G25 H25 K2.PhaseSquareA
set_option maxHeartbeats 0

theorem cell (pe : LegendreInputs.PrimeEstimates) (v : Cert) (r : BandRow) (H : ℚ)
    (e : AbelStep) (hH : r.hi=some H) (ok : check v r H e=true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨geo,cond⟩,exps⟩,panels⟩ := ok
  obtain ⟨m500,base2,sl0,sl1,sp,betapos,betamax,betamin,bpos,cp,cbound,cutQ,cutS,gpos,spent⟩ := cond
  obtain ⟨anchor,fits,zbase⟩ := exps
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he,_,_,_,curv,kpos⟩ := geo
  intro q prime below
  let E := (r.tau:ℝ)*logX n
  let u := (q:ℝ)/(2*n)
  let R := radius (Real.exp (v.c:ℝ)) u
  have mem : InCell r n e q := ⟨prime,below⟩
  have primeq := Nat.prime_of_mem_primesBelow (show q∈Nat.primesBelow _ from prime)
  have tp : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr ht
  have e0 : 0 < (ell0 r:ℝ) := Rat.cast_pos.mpr (mul_pos ht hl)
  have eL : (ell0 r:ℝ) ≤ E := by simpa [ell0,E] using mul_le_mul_of_nonneg_left hc.1 tp.le
  have eH : E ≤ (ellH r H:ℝ) := by
    simpa [E,ellH] using mul_le_mul_of_nonneg_left (hc.2 H (by simp [hH])) tp.le
  have ep : 0 < E := e0.trans_le eL
  have phaseMin : 0 < u := div_pos (Nat.cast_pos.mpr primeq.pos)
    (mul_pos (by norm_num) (Nat.cast_pos.mpr hn))
  obtain ⟨ql,qh⟩ := cellLogs r n q e mem
  have z : (scaleLo v:ℝ) ≤ (v.c:ℝ)+Real.log 2/2 ∧
      (v.c:ℝ)+Real.log 2/2 ≤ (scaleHi v:ℝ) := by
    dsimp [scaleLo,scaleHi];push_cast
    constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have startHi : slope1 r e ≤ top v r e ∧ scaleHi v ≤ (top v r e-slope1 r e)*ell0 r := by
    have p : 0 < ell0 r := mul_pos ht hl
    simp [top,sp,div_mul_cancel₀ _ p.ne',div_nonneg sp p.le]
  have startG : slope1 r e ≤ gTop v r e ∧
      scaleHi v+MovingGram.band v.m ≤ (gTop v r e-slope1 r e)*ell0 r := by
    have p : 0 < ell0 r := mul_pos ht hl
    have a := add_nonneg sp betapos.le
    simp [gTop,div_mul_cancel₀ _ p.ne',div_nonneg a p.le]
  obtain ⟨rm,logTop,topR,gR,lowR⟩ :=
    window (c:=(v.c:ℝ)) (m:=v.m) (E:=E) (E0:=(ell0 r:ℝ)) (EH:=(ellH r H:ℝ))
      (tau:=(r.tau:ℝ)) (beta:=(MovingGram.band v.m:ℝ)) (top:=(top v r e:ℝ))
      (rlo:=(slope0 r e:ℝ)) (rhi:=(slope1 r e:ℝ)) (bonus:=(bonus v:ℝ))
      (g:=(gTop v r e:ℝ)) (tlog:=(rawHi v r H e:ℝ)) hn primeq.pos (by omega) tp e0 eL eH rfl ql qh
      (by simp [slope0,slope1]) z
      ⟨Rat.cast_nonneg.mpr sl0.le,Rat.cast_nonneg.mpr sl1⟩ (by simp [rawLo])
      (base_exp anchor) (by simp [rawHi])
      (by exact_mod_cast startHi) (by exact_mod_cast startG) (by simp [bonus])
  have mr : v.m ≤ R := rm
  have hr : 1 < R := by omega
  have rpos : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 1 < (R:ℝ) := by exact_mod_cast hr
  have xp := raw_upper v r H e R (by omega) logTop fits
  have ph := phase v.k (by omega : 1 ≤ v.m) mr xp
  have delta : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 :=
    ⟨Rat.cast_pos.mpr hd,by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      ((Rat.cast_le (K:=ℝ)).mpr hd')⟩
  have phpos : 0 ≤ (Q7.phaseConst v.k v.m:ℝ) :=
    (show 0 ≤ (Q5.PhaseUniform.phaseCostU R:ℝ) by exact_mod_cast Q5.PhaseUniform.phaseCostU_nonneg R).trans ph
  have gram := MovingGram.floor m500 mr
  have gp : 0 < Real.log R+(MovingGram.band v.m:ℝ) :=
    add_pos_of_nonneg_of_pos (Real.log_natCast_nonneg R) (Rat.cast_pos.mpr betapos)
  have bz : (v.base:ℝ) ≤ (r.kernel n).z := by
    have raw:=base_exp zbase
    change (v.base:ℝ) ≤ r.cut n r.a
    rw [cut_exponential,mul_right_comm (r.tau:ℝ) (logX n) (r.a:ℝ)]
    push_cast at raw
    exact raw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1
      (mul_nonneg tp.le (Rat.cast_nonneg.mpr ha))))
  have bp2 : (2:ℝ) ≤ v.base := by exact_mod_cast base2
  have bp : 0 < (v.base:ℝ)-1 := by linarith
  have rho : (ratio v:ℝ)=(v.base:ℝ)/(v.base-1) := by simp [ratio]
  obtain ⟨qz,qy⟩ := domain q mem
  apply physical pe r n q R hn ⟨primeq,qz,qy⟩ hk delta hr
    ⟨rpos,cutoff rfl ep.le (by omega) primeq.pos ql qh topR
      (by exact_mod_cast cutQ) (by exact_mod_cast cutS)⟩
    (Real.exp (v.c:ℝ)) u E (ellH r H) (slope0 r e) (bonus v) (correction v r)
    (Q7.phaseConst v.k v.m) (amplitude r e) e.height (Real.exp_pos _).le phaseMin rfl rfl
    rfl ep eH (Rat.cast_pos.mpr sl0) (Rat.cast_pos.mpr bpos)
    (Rat.cast_nonneg.mpr cp) (Rat.cast_le.mpr cbound) (Rat.cast_nonneg.mpr kpos.le)
    (amp rfl ep ql he curv) (lowR.trans gram) ph
    (correction_ok v r delta.1 (by linarith [delta.2]) phpos)
  · apply singleton (A:=affineA v r e) (B:=affineB v r e) (lo:=r.a) (hi:=top v r e)
      (base:=(v.base:ℝ)) (rho:=(ratio v:ℝ)) rfl e0 eL (Rat.cast_pos.mpr gpos)
      hr' gp gram gR topR le_rfl (by linarith) bz
    · rw [rho];exact (le_div_iff₀ bp).mpr (by linarith)
    · rw [rho,div_mul_cancel₀ _ bp.ne']
    · rw [show (1.48:ℝ)=37/25 by norm_num]
      simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr betamax)
    · have log2 := Real.log_le_log (by norm_num : 0 < (2:ℝ)) bp2
      have b := (Rat.cast_le (K:=ℝ)).mpr betamin
      push_cast at b
      linarith only [b,Real.log_two_gt_d9,log2]
    · rw [show (1.48:ℝ)=37/25 by norm_num];simp [affineA]
    · simp [affineB]
    · exact panels
  · have bound := (Rat.cast_le (K:=ℝ)).mpr spent
    simpa [fee] using bound

theorem job (pe : LegendreInputs.PrimeEstimates) (v : Cert) (r : BandRow) (j : BlockJob)
    (e : AbelStep) (H : ℚ) (hh : r.hi=some H) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (ok : check v r H e=true) : PrimeHeightJob r j e := by
  intro n hn hc q hq hs
  have hk := (G21.band_geometry r n hn hc geo degree).1
  have paid := cell pe v r H e hh ok n hn hc hk (by
    intro p hp
    have a : r.cut n r.a ≤ r.cut n e.lo := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast lo)
    have b : r.cut n e.hi ≤ r.cut n r.U := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast up)
    exact ⟨a.trans hp.2, ((G22.mem_primesLT_iff.mp hp.1).2).trans_le b⟩)
  rw [point]
  simpa only [OuterKernel.remainderAt,add_zero] using paid q hq hs

#print axioms cell
#print axioms job
end ClosedCusp.MovingRadius
