import PrimeAlternative.ExactRayTerms

namespace PrimeAlternative.K1Ray
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Next.Wide DC950_0
open LegendreP2.Interval
noncomputable section

def exactBill (v : Entry) : ℚ := (9/100)*(1/200)*(r.tau/2)*950^2*
  (expPoint 30 ((mainPower v-1/2)*950)).hi

def exactCheck (v : Entry) : Bool := decide
  (12/25 ≤ mainPower v ∧ mainPower v ≤ 243/500 ∧ 80 ≤ 950*r.tau*v.rad ∧
   oddAmplitude r (B v).lo ≤ 1/3 ∧ exactBill v ≤ (B v).oscillation-cap v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem exactChecks : rows.all (fun v => if v.layout=.ge then exactCheck v else true)=true := by decide +kernel

theorem minor_fee {L x : ℝ} (h : 950≤L) (hx : 12/25 ≤ x) :
    6*L*exp ((23/50)*L) ≤ (1/10000)*exp (x*L) := by
  have lp : 0<L := by linarith
  have scale : L/950 ≤ exp ((L-950)/50) :=
    (show L/950 ≤ (L-950)/50+1 by linarith).trans (add_one_le_exp _)
  have start : (6*950:ℝ) < (1/10000)*exp (950/50) := by interval_cert 32 20
  have m := mul_le_mul start.le scale (by positivity) (by positivity)
  rw [mul_assoc (1/10000:ℝ),←exp_add,show (950/50:ℝ)+(L-950)/50=L/50 by ring] at m
  have m2 := mul_le_mul_of_nonneg_right m (exp_pos ((23/50)*L)).le
  rw [mul_assoc (1/10000:ℝ),←exp_add,show L/50+(23/50)*L=(12/25)*L by ring] at m2
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx lp.le)) (by norm_num))
  linarith only [m2]

theorem exact_tariff (v : Entry) (hv : v∈rows) (ly : v.layout=.ge) {L : ℝ} (h : 950≤L) :
    ((9/100:ℝ)*L)*((1/200)*exp ((mainPower v:ℝ)*L)) ≤
      (2*exp (L/2)/((r.tau:ℝ)*L))*((B v).oscillation-cap v:ℚ) := by
  have ck : exactCheck v=true := by simpa [ly] using List.all_eq_true.mp exactChecks v hv
  obtain ⟨_,gap,_,_,cost⟩ := of_decide_eq_true ck
  let z := (mainPower v:ℝ)
  have zx : z ≤ 243/500 := by have c:=(Rat.cast_le (K:=ℝ)).mpr gap;push_cast at c;exact c
  have lp : 0<L := by linarith
  have τ : 0<(r.tau:ℝ) := by change 0<((267/500:ℚ):ℝ);norm_num
  have rise : L/950 ≤ exp (((1/2-z)/2)*(L-950)) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr zx) (sub_nonneg.mpr h),h]
  have pw : (L/950)^2 ≤ exp ((1/2-z)*(L-950)) := by
    calc _ ≤ (exp (((1/2-z)/2)*(L-950)))^2 := by gcongr
         _ = _ := by rw [←exp_nat_mul];congr 1;push_cast;ring
  have fund := (Rat.cast_le (K:=ℝ)).mpr cost
  unfold exactBill at fund
  push_cast at fund
  have atleft := (expPoint_sound 30 ((mainPower v-1/2)*950)).2
  push_cast at atleft
  let coeff := (9/100:ℝ)*(1/200)*((r.tau:ℝ)/2)
  have cp : 0≤coeff := by dsimp [coeff];positivity
  have left : coeff*950^2*exp ((z-1/2)*950) ≤ ((B v).oscillation:ℝ)-(cap v:ℝ) :=
    (mul_le_mul_of_nonneg_left atleft (by positivity : 0≤coeff*950^2)).trans fund
  have inv : 0 < exp ((z-1/2)*950) := exp_pos _
  have sc := mul_le_mul_of_nonneg_left pw (show 0 ≤ coeff*950^2*exp ((z-1/2)*950) by positivity)
  have scaled := mul_le_mul_of_nonneg_right left (exp_pos ((1/2-z)*(L-950))).le
  have paid := sc.trans scaled
  have moving := mul_le_mul_of_nonneg_right paid (exp_pos ((z-1/2)*(L-950))).le
  have id1 : exp ((1/2-z)*(L-950))*exp ((z-1/2)*(L-950))=1 := by rw [←exp_add];ring_nf;exact exp_zero
  have id2 : exp ((z-1/2)*950)*exp ((z-1/2)*(L-950))=exp ((z-1/2)*L) := by rw [←exp_add];congr 1;ring
  have m : coeff*L^2*exp ((z-1/2)*L) ≤ ((B v).oscillation:ℝ)-(cap v:ℝ) := by
    rw [mul_assoc (((B v).oscillation:ℝ)-(cap v:ℝ)),id1,mul_one] at moving
    rw [←id2]
    nlinarith only [moving]
  have res := mul_le_mul_of_nonneg_right m (exp_pos (L/2)).le
  rw [mul_assoc (coeff*L^2),←exp_add,show (z-1/2)*L+L/2=z*L by ring] at res
  push_cast
  rw [show 2*exp (L/2)/((r.tau:ℝ)*L)*(((B v).oscillation:ℝ)-(cap v:ℝ))=
    (2*exp (L/2)*(((B v).oscillation:ℝ)-(cap v:ℝ)))/((r.tau:ℝ)*L) by ring,
    le_div_iff₀ (mul_pos τ lp)]
  dsimp only [coeff,z] at res
  linarith only [res]

#print axioms exact_tariff
end
end PrimeAlternative.K1Ray
