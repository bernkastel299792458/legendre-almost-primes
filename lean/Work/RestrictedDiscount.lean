import SharpPlan
import Direct
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
noncomputable section
set_option maxHeartbeats 1500000

def restrictedSlope (r : BandRow) (rad cut gain : ℚ) : Prop := OnRow r fun n =>
  ((rad:ℝ)+gain)*((r.tau:ℝ)*logX n) ≤ gram (gramSupport (r.cut n rad) (r.cut n cut))

theorem slopeFromSlab (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (rad cut gain top : ℚ) (w : GramWitness) (endpoint : r.hi=some top)
    (ck : restrictedSlabOK rad cut (r.tau*r.lo) (r.tau*top) gain w) :
    restrictedSlope r rad cut gain := by
  intro n hn hc
  let ell := (r.tau:ℝ)*logX n
  have e0 : ((r.tau*r.lo:ℚ):ℝ) ≤ ell := by
    push_cast; exact mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr ha.2.1.le)
  have e1 : ell ≤ ((r.tau*top:ℚ):ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (hc.2 top (by simp [endpoint])) (Rat.cast_nonneg.mpr ha.2.1.le)
  have slope := restrictedSlab_lower pe H25.squareAPI rad cut _ _ gain w ck ell e0 e1
  have c (v : ℚ) : r.cut n v=exp ((v:ℝ)*ell) := by
    change exp _ ^ (v:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp,mul_comm]
  simpa only [c] using slope

theorem slopeFromRay (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (rad cut gain : ℚ) (w : GramWitness)
    (ck : restrictedSlabOK rad cut (r.tau*r.lo) (r.tau*r.lo) gain w)
    (decay : K1Next.raySlope rad cut (r.tau*r.lo) gain w ≤ 0) :
    restrictedSlope r rad cut gain := by
  intro n hn hc
  let ell := (r.tau:ℝ)*logX n
  have e0 : ((r.tau*r.lo:ℚ):ℝ) ≤ ell := by
    push_cast; exact mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr ha.2.1.le)
  have slope := K1Next.gramRay pe rad cut (r.tau*r.lo) gain w ck decay ell e0
  have c (v : ℚ) : r.cut n v=exp ((v:ℝ)*ell) := by
    change exp _ ^ (v:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp,mul_comm]
  simpa only [c] using slope

theorem restrictedDiscount {R C rad gain alpha a ell ell0 : ℝ} {p : ℕ} (prime : p.Prime)
    (hR : 1<R) (inside : (p:ℝ)<R) (large : 28≤log p) (below : a*ell ≤ log p)
    (el : ell0≤ell) (ep : 0<ell0) (scale : log R=rad*ell)
    (positive : 0<rad+gain) (den : (rad+gain)*ell ≤ gram (gramSupport R C))
    (a0 : 0≤alpha) (a1 : alpha≤1) (test : 1.481 ≤ ((1-alpha)*a+gain-0.00001*rad)*ell0) :
    alpha*(log p/ell) ≤ (rad+gain)*(1+selbergCoeff (gramSupport R C) p) := by
  have hp : (0:ℝ)<p := by exact_mod_cast prime.pos
  have e := ep.trans_le el
  have pbig : (100001:ℝ) ≤ p := by
    have t : (100001:ℝ)<exp 12 := by interval_cert 28 16
    exact (t.le.trans (exp_le_exp.mpr (by linarith only [large]))).trans_eq (exp_log hp)
  have infl : (p:ℝ)/((p:ℝ)-1) ≤ 1.00001 := by
    rw [div_le_iff₀ (by linarith only [pbig] : (0:ℝ)<p-1)]
    linarith only [pbig]
  have up := (G13.full_gram (R/p) ((one_le_div hp).mpr inside.le)).2.1
  rw [log_div (zero_lt_one.trans hR).ne' hp.ne',scale] at up
  have pos : 0 ≤ gram (gramSupport (R/p) (R/p)) := sum_nonneg fun _ _ => by positivity
  let v := selbergCoeff (gramSupport R C) p
  have err : |v| * ((rad+gain)*ell) ≤ 1.00001*(rad*ell-log p+1.48) :=
    (mul_le_mul_of_nonneg_left den (abs_nonneg v)).trans
      ((primeCoeff_gram R C p prime hR).trans (mul_le_mul infl up pos (by norm_num)))
  have low := mul_le_mul_of_nonneg_right (neg_le_abs v) (mul_nonneg positive.le e.le)
  have coeff : 0 ≤ (1-alpha)*a+gain-0.00001*rad :=
    nonneg_of_mul_nonneg_left (by linarith only [test]) ep
  have front := test.trans (mul_le_mul_of_nonneg_left el coeff)
  have logp := mul_le_mul_of_nonneg_left below (sub_nonneg.mpr a1)
  rw [←mul_div_assoc,div_le_iff₀ e]
  change alpha*log p ≤ (rad+gain)*(1+v)*ell
  linarith only [front,logp,err,low,large]

#print axioms slopeFromSlab
#print axioms slopeFromRay
#print axioms restrictedDiscount
end
end K1Next.Wide
