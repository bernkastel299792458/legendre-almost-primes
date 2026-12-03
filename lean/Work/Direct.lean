import HardPrice
import LegendreP2.Proofs.G28.RestrictedSlab
import LegendreP2.Proofs.G12.Support

namespace K1Next
open LegendreP2.Skeleton LegendreP2.Proofs G28 G25 H28 K1Tail.Ray Real Finset LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def raySlope (rad cut lo gain : ℚ) (v : GramWitness) : ℚ :=
  gain+(1+1/1000000000)*(rad*v.logUpper-(rad-cut)+(rad-cut)*(v.tier/(cut*lo)^3))

theorem gramRay (pe : LegendreInputs.PrimeEstimates) (rad cut lo gain : ℚ) (v : GramWitness)
    (ok : restrictedSlabOK rad cut lo lo gain v) (slope : raySlope rad cut lo gain v ≤ 0)
    (ell : ℝ) (hl : (lo:ℝ)≤ell) :
    ((rad:ℝ)+gain)*ell ≤ gram (gramSupport (Real.exp (rad*ell)) (Real.exp (cut*ell))) := by
  let hi : ℚ := ⌈ell⌉₊
  have endR : ell ≤ (hi:ℝ) := by simpa [hi] using Nat.le_ceil ell
  have endQ : lo ≤ hi := Rat.cast_le.mp (hl.trans endR)
  apply restrictedSlab_lower pe H25.squareAPI rad cut lo hi gain v _ ell hl endR
  obtain ⟨a,b,c,_,d,e,f,g,h,i,j,k,l⟩ := ok
  refine ⟨a,b,c,endQ,d,e,f,g,h,i,j,k,?_⟩
  exact (mul_le_mul_of_nonpos_left endQ slope).trans l

def rayBase : ℚ := r.tau*r.lo
def rhoGap (rad : ℚ) (s : AbelStep) : ℚ := 1/2-r.tau*(2*rad+s.hi)
def rayFactor (rad b : ℚ) (s : AbelStep) : ℚ :=
  (18/5/b)^2*(expPoint 20 (-(rhoGap rad s)*r.lo)).hi/(2*rayBase)
def directOK (rad b : ℚ) (s : AbelStep) : Prop :=
  0 < rad ∧ 0 < b ∧ 0 ≤ rhoGap rad s ∧ 0 ≤ s.lo ∧ r.a ≤ s.lo ∧ s.hi ≤ r.U ∧
   oddAmplitude r s.lo*(1/b+rayFactor rad b s) ≤ s.height
instance (rad b : ℚ) (s : AbelStep) : Decidable (directOK rad b s) := by unfold directOK;infer_instance

theorem sharpRestricted (r : BandRow) (n q : ℕ) (hn : 1≤n) (hq : 0<q)
    (hard : r.delta=0) (R C G : ℝ) (hR : 1<R) (hz : C ≤ (r.kernel n).z)
    (hg : 0<G) (cap : G ≤ gram (gramSupport R C)) :
    quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) ≤
      (2*n/q)*(1/G) + (R*(18/5)/G)^2 := by
  let S := gramSupport R C
  have closed : divClosed S := G12.support_divClosed hR
  have ct : ∀ e∈S, ∀ p∈e.primeFactors, (p:ℝ)<(r.kernel n).z := fun e he p hp =>
    ((mem_filter.mp he).2.2.2 p hp).trans_le hz
  have raw := pairSift_le_gram_norm H25.squareAPI r n q (r.kernel n).z S closed hn hq hard ct
  rw [K1Tail.Ray.quotient_eq r n q hq] at raw
  apply raw.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hg cap) (by positivity)
  · have moment := hardMoment S R closed (by linarith) (fun m hm =>
        (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hm).1)).le)
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hg)]
    have top := pow_le_pow_left₀ hg.le cap 2
    calc _ = G^2*(∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right top (sum_nonneg (fun _ _ => abs_nonneg _))
         _ ≤ _ := moment

theorem directCharge (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (rad b : ℚ)
    (v : GramWitness) (ck : restrictedSlabOK rad r.a rayBase rayBase (b-rad) v)
    (sl : raySlope rad r.a rayBase (b-rad) v ≤ 0) (ok : directOK rad b s)
    (n q : ℕ) (hn : 1≤n) (hc : r.Contains (logX n))
    (qm : q∈LegendreInputs.primesLT (r.cut n s.hi)) (qlo : r.cut n s.lo ≤ (q:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*s.height/q := by
  obtain ⟨rp,bp,gp,s0,sm,sx,price⟩ := ok
  let L := logX n
  let ell := (r.tau:ℝ)*L
  let R := exp ((rad:ℝ)*ell)
  let C := exp ((r.a:ℝ)*ell)
  let H : ℝ := 2*n/q
  let B : ℝ := b
  let E : ℝ := (expPoint 20 (-(rhoGap rad s)*r.lo)).hi
  have bt : 0 < B := Rat.cast_pos.mpr bp
  have tt : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have lo : 0 < (rayBase:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have el : (rayBase:ℝ) ≤ ell := by
    unfold rayBase; push_cast; exact mul_le_mul_of_nonneg_left hc.1 tt.le
  have ep : 0<ell := lo.trans_le el
  have rbig : 1<R := one_lt_exp_iff.mpr (mul_pos (Rat.cast_pos.mpr rp) ep)
  have Ccut : C = (r.kernel n).z := by
    change _ = r.cut n r.a
    rw [Q7.cut_eq_exp]; dsimp [C,ell,L]; ring_nf
  have gram := gramRay pe rad r.a rayBase (b-rad) v ck sl ell el
  push_cast at gram
  rw [show (rad:ℝ)+((b:ℝ)-rad) = b by ring] at gram
  obtain ⟨prime,hqu⟩ := G22.mem_primesLT_iff.mp qm
  have qp := prime.pos
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hp : 0<H := by dsimp [H]; positivity
  have kp := (G21.band_geometry r n hn hc admissible degree).1
  have zq : (r.kernel n).z ≤ q := le_trans
    (Real.rpow_le_rpow_of_exponent_le kp.base.le (Rat.cast_le.mpr sm)) qlo
  have yq : (q:ℝ)<(r.kernel n).y := hqu.trans_le (Real.rpow_le_rpow_of_exponent_le kp.base.le (Rat.cast_le.mpr sx))
  have A := G28.amplitude_le r n q s kp qp s0 qlo
  have a0 := sub_nonneg.mpr (min_le_left _ _ : (r.kernel n).w q ≤ (r.kernel n).W)
  have charge := (G25.wheel_amplitude_bound r n q qp kp zq yq).trans
    (mul_le_mul_of_nonneg_left (sharpRestricted r n q hn qp rfl R C (B*ell)
      rbig Ccut.le (mul_pos bt ep) gram) a0)
  have expbound : R^2*(q:ℝ) ≤ n*E := by
    rw [Q7.cut_eq_exp] at hqu
    have ah := (le_of_lt hqu)
    have rn := Q7.exp_half_logX n hn
    have identity : R^2*exp ((r.tau:ℝ)*(logX n)*s.hi) = (n:ℝ)*exp (-(rhoGap rad s:ℝ)*L) := by
      rw [←rn]
      dsimp [R,ell,L,rhoGap]; push_cast
      rw [pow_two,←Real.exp_add,←Real.exp_add,←Real.exp_add]
      congr 1; ring
    have ex := (expPoint_sound 20 (-(rhoGap rad s)*r.lo)).2
    push_cast at ex
    have neg : -(rhoGap rad s:ℝ)*L ≤ -(rhoGap rad s:ℝ)*(r.lo:ℝ) :=
      mul_le_mul_of_nonpos_left hc.1 (neg_nonpos.mpr (Rat.cast_nonneg.mpr gp))
    calc _ ≤ _ := mul_le_mul_of_nonneg_left ah (sq_nonneg R)
         _ = _ := identity
         _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr neg).trans ex) np.le
  have E0 : 0≤E := by
    have v := (expPoint_sound 20 (-(rhoGap rad s)*r.lo)).2
    exact (exp_pos _).le.trans v
  have fee0 : 0≤(rayFactor rad b s:ℝ) := by unfold rayFactor; push_cast; positivity
  have mainId : H*(1/(B*ell))*ell = H*(1/B) := by field_simp
  have feeId : (R*(18/5)/(B*ell))^2*ell ≤ H*(rayFactor rad b s:ℝ) := by
    have a := mul_le_mul_of_nonneg_right expbound (show (0:ℝ)≤(18/5)^2 by norm_num)
    have en := mul_le_mul_of_nonneg_right el (mul_nonneg np.le E0)
    unfold rayFactor
    push_cast
    change _ ≤ 2*n/q * ((18/5/B)^2*E/(2*(rayBase:ℝ)))
    rw [show (R*(18/5)/(B*ell))^2*ell = R^2 * (18/5)^2/(B^2*ell) by field_simp]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos bt) ep)).mpr
    field_simp [bt.ne',lo.ne'] at ⊢
    nlinarith only [mul_le_mul_of_nonneg_right a lo.le, mul_le_mul_of_nonneg_right en (show (0:ℝ)≤(18/5)^2 by norm_num)]
  have cash : (H*(1/(B*ell))+(R*(18/5)/(B*ell))^2)*ell ≤ H*(1/B+(rayFactor rad b s:ℝ)) := by
    rw [add_mul,mainId,mul_add]; linarith only [feeId]
  have priceR := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at priceR
  have raw : outerCharge r n q * ell ≤ H*(s.height:ℝ) := by
    calc _ ≤ (((r.kernel n).W-(r.kernel n).w q)*
           (H*(1/(B*ell))+(R*(18/5)/(B*ell))^2))*ell := mul_le_mul_of_nonneg_right charge ep.le
         _ = _ := mul_assoc _ _ _
         _ ≤ ((r.kernel n).W-(r.kernel n).w q)*(H*(1/B+(rayFactor rad b s:ℝ))) := mul_le_mul_of_nonneg_left cash a0
         _ ≤ (oddAmplitude r s.lo:ℝ)*(H*(1/B+(rayFactor rad b s:ℝ))) := mul_le_mul_of_nonneg_right A (by positivity)
         _ = H*((oddAmplitude r s.lo:ℝ)*(1/B+(rayFactor rad b s:ℝ))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left priceR hp.le
  calc _ ≤ _ := (le_div_iff₀ ep).mpr raw
       _ = _ := by unfold BandRow.unitMass; change _ = (1-(↑(0:ℚ):ℝ))*(2*n)/((r.tau:ℝ)*logX n)*s.height/q; push_cast; dsimp [H,ell,L]; ring

#print axioms gramRay
#print axioms directCharge
end
end K1Next
