import SmoothPrices.Radius
import RaySharp
import LegendreP2.Proofs.G25.RoughWheel
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28 Real
noncomputable section
set_option maxHeartbeats 0

def bonus (N : ℕ) : ℚ :=
  if 100000 ≤ N then 131/100 else if 20000 ≤ N then 13/10 else if 10000 ≤ N then 129/100
  else if 5000 ≤ N then 51/40 else 122/100
theorem bonus_sound {N : ℕ} {R : ℝ} (minN : 500 ≤ N) (low : (N:ℝ) ≤ R) :
    Real.log R + (bonus N:ℝ) ≤ gram (gramSupport R R) := by
  unfold bonus
  split_ifs with a b c d
  · convert K2.GramFloorA.strong R ((by exact_mod_cast a : (100000:ℝ) ≤ N).trans low) using 1 <;> norm_num
  · convert K2.GramFloorA.twenty R ((by exact_mod_cast b : (20000:ℝ) ≤ N).trans low) using 1 <;> norm_num
  · convert K2.GramFloorA.ten R ((by exact_mod_cast c : (10000:ℝ) ≤ N).trans low) using 1 <;> norm_num
  · convert K2.GramFloorA.five R ((by exact_mod_cast d : (5000:ℝ) ≤ N).trans low) using 1 <;> norm_num
  · convert RealGram.floor500 R ((by exact_mod_cast minN : (500:ℝ) ≤ N).trans low) using 1 <;> norm_num

def PointOK (r : BandRow) (h : ℚ) (s : AbelStep) (w : Radius) (v : Rates) : Prop :=
  w.ok r h s.hi ∧ v.ok (r.tau*r.lo) (r.tau*h) ∧ 500 ≤ w.N ∧ w.g ≤ r.a ∧
  w.off ≤ (r.a-w.g)*(r.tau*r.lo) ∧ w.g=v.g ∧ w.off+bonus w.N=v.d ∧
  w.F^2*phaseConst w.K w.N/(4*r.delta*(1-r.delta)) ≤ v.phase ∧
  0 ≤ s.lo ∧ r.a ≤ s.lo ∧ s.hi ≤ r.U ∧ oddAmplitude r s.lo*(v.main+v.err) ≤ s.height
instance (r : BandRow) (h : ℚ) (s : AbelStep) (w : Radius) (v : Rates) :
    Decidable (PointOK r h s w v) := by unfold PointOK;infer_instance

theorem pointPaid {r : BandRow} {h : ℚ} (row : rowOK r h) (j : BlockJob) (s : AbelStep)
    (w : Radius) (v : Rates) (ok : PointOK r h s w v) (model : j.model=.pointwise)
    (valid : OnRow r fun n=>(r.kernel n).Valid) : PrimeHeightJob r j s := by
  obtain ⟨rw0,rv,minN,ga,offp,gv,dv,phase,s0,ale,ule,price⟩:=ok
  intro n hn hc q hq lower
  have rf := facts row hn hc
  let x := (r.tau:ℝ)*logX n
  let R := exp ((w.g:ℝ)*x+w.off)
  let G := (v.g:ℝ)*x+v.d
  obtain ⟨qp,qu⟩ := G22.mem_primesLT_iff.mp hq
  obtain ⟨N0,Ku,size⟩ := w.bounds rw0 rf qu.le
  have two : (2:ℝ) ≤ R := (by exact_mod_cast (by omega : 2 ≤ w.N) : (2:ℝ) ≤ w.N).trans N0
  have cut : R ≤ (r.kernel n).z := by
    change R ≤ r.cut n r.a
    rw [Q7.cut_eq_exp]
    apply exp_le_exp.mpr
    have base : (w.off:ℝ) ≤ ((r.a:ℝ)-w.g)*((r.tau:ℝ)*r.lo) := by exact_mod_cast offp
    have el : (r.tau:ℝ)*r.lo ≤ x := by simpa [ellLo,x] using rf.ell_lo
    have bound := base.trans (mul_le_mul_of_nonneg_left el (sub_nonneg.mpr (Rat.cast_le.mpr ga)))
    change (w.g:ℝ)*x+w.off ≤ x*r.a
    linarith only [bound]
  have gram : G ≤ gram (gramSupport R R) := by
    have b := bonus_sound minN N0
    change log R+(bonus w.N:ℝ) ≤ gram (gramSupport R R) at b
    have lg : log R=(v.g:ℝ)*x+w.off := by
      dsimp only [R]
      rw [log_exp,gv]
    rw [lg] at b
    have d := (Rat.cast_inj (α:=ℝ)).mpr dv
    push_cast at d
    dsimp only [G]
    linarith only [b,d]
  have lb : (0:ℝ)<(v.g:ℝ)*((r.tau:ℝ)*r.lo)+v.d := by exact_mod_cast rv.2.2.2.2.1
  have gv0 := (Rat.cast_nonneg (K:=ℝ)).mpr rv.2.2.1
  have ep : (r.tau:ℝ)*r.lo ≤ x := by simpa [x,ellLo] using rf.ell_lo
  have gp : 0<G := lb.trans_le (add_le_add (mul_le_mul_of_nonneg_left ep gv0) le_rfl)
  have hδ : 0<(r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 :=
    ⟨Rat.cast_pos.mpr rf.delta.1,by simpa using (Rat.cast_le (K:=ℝ)).mpr rf.delta.2⟩
  have physical := pairSieve_scalar r n q (r.kernel n).z R R G w.F w.K w.N hn qp.pos hδ
    (by linarith only [two]) cut gp gram (Rat.cast_nonneg.mpr rw0.2.2.1) size (by omega) N0 Ku
  rw [K1Tail.Ray.quotient_eq r n q qp.pos] at physical
  have hk := valid n hn hc
  have zq : (r.kernel n).z ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hk.base.le (Rat.cast_le.mpr ale)).trans lower
  have qy := qu.trans_le (Real.rpow_le_rpow_of_exponent_le hk.base.le (Rat.cast_le.mpr ule))
  have A0 := sub_nonneg.mpr (min_le_left _ _ : (r.kernel n).w q ≤ (r.kernel n).W)
  have source := (G25.wheel_amplitude_bound r n q qp.pos hk zq qy).trans (mul_le_mul_of_nonneg_left physical A0)
  have num := (Rat.cast_le (K:=ℝ)).mpr phase
  push_cast at num
  have phaseLe : (w.F:ℝ)^2*(phaseConst w.K w.N:ℝ)/(4*r.delta*(1-r.delta)*G^2) ≤ (v.phase:ℝ)/G^2 := by
    simpa only [div_div] using div_le_div_of_nonneg_right num (sq_nonneg G)
  have priceR := v.fund rv x G rf.ell_lo rf.ell_hi le_rfl
  have rate := (mul_le_mul_of_nonneg_left (add_le_add le_rfl phaseLe) rf.ell_pos.le).trans priceR
  rw [model]
  change outerCharge r n q ≤ r.unitMass n*s.height/q+0
  rw [add_zero]
  apply source.trans
  exact normalized rf A0 (amplitude_le r n q s hk qp.pos s0 lower)
    ((Rat.cast_nonneg (K:=ℝ)).mpr (add_nonneg rv.2.2.2.2.2.2.1 rv.2.2.2.2.2.2.2.1))
    rate (by exact_mod_cast price)
#print axioms pointPaid
end
end K1Next.SmoothPrices
