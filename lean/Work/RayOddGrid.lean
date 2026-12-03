import RayOddEnvelope
namespace K1Next.Wide.RayOdd
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G28 H28 Finset Real
noncomputable section
set_option maxHeartbeats 1200000

theorem polynomialTail (t : ℝ) (tt : 4300≤t) :
    2000*t^3*exp (-(23/2000)*t) ≤ 1/10000000 := by
  have h := G26.tail_power 2000 (23/2000) 4300 t 3 (by norm_num) (by norm_num) (by norm_num) tt (by norm_num)
  exact (h.trans_lt (by interval_cert 160 20)).le

theorem uniformLog (t k : ℝ) (K : ℕ) (tt : 10≤t) (k1 : k≤1) (order : (K:ℝ)≤exp (k*t)) :
    4+3/Real.pi*log (2+12*((K:ℝ)*(exp t/2+exp (t/2)))) ≤ 3*t := by
  have tn : 0≤t := by linarith
  have ep := exp_pos (k*t)
  have et := one_le_exp tn
  have kl := mul_le_mul_of_nonneg_right k1 tn
  have kbd : (K:ℝ) ≤ exp t := order.trans (exp_le_exp.mpr (by simpa using kl))
  have half : exp (t/2) ≤ exp t := exp_le_exp.mpr (by linarith)
  have bound : 2+12*((K:ℝ)*(exp t/2+exp (t/2))) ≤ 32*exp (t+t) := by
    rw [exp_add]
    have sb : exp t/2+exp (t/2) ≤ 2*exp t := by linarith only [half,(exp_pos t)]
    have left := mul_le_mul kbd sb (by positivity) (exp_nonneg _)
    have e2 : 1≤exp t*exp t := one_le_mul_of_one_le_of_one_le et et
    nlinarith only [left,e2]
  have lg := log_le_log (by positivity) bound
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at lg
  have l32 : log 32 ≤ 4 := (by interval_cert 22 12 : log 32 < (4:ℝ)).le
  have ratio : 3/Real.pi ≤ 1 := (div_le_one pi_pos).mpr pi_gt_three.le
  have lh : log (2+12*((K:ℝ)*(exp t/2+exp (t/2)))) ≤ 4+2*t := by linarith only [lg,l32]
  have p : 0≤log (2+12*((K:ℝ)*(exp t/2+exp (t/2)))) := log_nonneg (by
    have pos : 0≤12*((K:ℝ)*(exp t/2+exp (t/2))) := by positivity
    linarith)
  linarith only [mul_le_mul ratio lh p (by norm_num : (0:ℝ)≤1),tt]

theorem uniformClosed (outer : Bool) (t u s k d alpha tau : ℝ) (m : ℕ)
    (tt : 4300≤t) (k0 : 0≤k) (k1 : k≤1) (d0 : 0≤d) (d1 : d≤1)
    (a0 : 0≤alpha) (a1 : alpha≤1) (tau0 : 0≤tau) (tau1 : tau≤1)
    (one : slope outer u s 0 1 (1/2) 0 ≤ -(23/2000))
    (two : slope outer u s 0 (1/2) 1 0 ≤ -(23/2000))
    (three : slope outer u s (-1/2) (3/2) (3/2) 0 ≤ -(23/2000))
    (four : slope outer u s (1/4) (1/4) (3/4) (k/4) ≤ -(23/2000)) :
    let v : OddSpectrum := ⟨outer,⌊exp (k*t)⌋₊,0,0,0⟩
    oddNormalized v m u s (10331/100000) d t (3*t) alpha tau t (rayMomentCap (k*t)) ≤ 1/10000000 := by
  intro v
  have tn : 0≤t := by linarith
  have kt := mul_nonneg k0 tn
  have kp : k*t≤t := by simpa using mul_le_mul_of_nonneg_right k1 tn
  have flat : rayMomentCap (k*t) .flat ≤ 2*t := by
    change 1/2+(1+k*t)/Real.pi ≤ 2*t
    have r : (1+k*t)/Real.pi ≤ (1+t)/1 := div_le_div₀ (by positivity) (by linarith only [kp]) (by norm_num) (by linarith only [pi_gt_three])
    linarith only [r,tt]
  have inv : rayMomentCap (k*t) .invRoot ≤ 2 := by
    change 1/2+3/Real.pi ≤ 2
    linarith only [(div_le_one pi_pos).mpr pi_gt_three.le]
  have qr : rayMomentCap (k*t) .fourthRoot ≤ 3*exp ((k/4)*t) := by
    change (1/2+4/Real.pi)*exp (k*t/4) ≤ _
    rw [show k*t/4=k/4*t by ring]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    have r : 4/Real.pi≤2 := (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_three])
    linarith only [r]
  exact (rayEnvelope v m u s t k (23/2000) d (3*t) alpha tau (rayMomentCap (k*t)) (by linarith)
    d0 d1 (by positivity) le_rfl a0 a1 tau0 tau1 (fun p=>by cases p <;> simp only [rayMomentCap] <;> positivity)
    flat inv qr one two three four).trans (polynomialTail t tt)

theorem gridBound (outer : Bool) (t u s k d alpha tau z : ℝ) (Q : Finset ℕ)
    (rs : RosserAPI) (tt : 4300≤t) (k0 : 0≤k) (k1 : k≤1) (d0 : 0≤d) (d1 : d≤1)
    (a0 : 0≤alpha) (a1 : alpha≤1) (tau0 : 0<tau) (tau1 : tau≤1)
    (qmem : ∀ q∈Q, 0<q ∧ (q:ℝ)≤exp (u*t)) (ybig : 100≤exp (s*t))
    (one : slope outer u s 0 1 (1/2) 0 ≤ -(23/2000)) (two : slope outer u s 0 (1/2) 1 0 ≤ -(23/2000))
    (three : slope outer u s (-1/2) (3/2) (3/2) 0 ≤ -(23/2000))
    (four : slope outer u s (1/4) (1/4) (3/4) (k/4) ≤ -(23/2000)) :
    let v : OddSpectrum := ⟨outer,⌊exp (k*t)⌋₊,0,0,1/10000000⟩
    oddGridCharge Q (u*t) z (exp (s*t)) v d t (exp t/2) (exp (t/2)) alpha ≤ (2*exp (t/2)/(tau*t))*(1/10000000) := by
  classical
  intro v
  let qs := Q.image (oddBin (exp (u*t)))
  let m := qs.sup id+1
  have cover : qs⊆range m := fun q h=>mem_range.mpr (Nat.lt_succ_of_le (qs.le_sup (f:=id) h))
  have big (ij : ℕ × ℕ) (hi : ij∈gridIndices Q (exp (u*t)) z (exp (s*t))) :
      1≤oddBoxTop (exp (u*t)) ij.1 ∧ 1≤oddBoxTop (0.10331*exp (s*t)) ij.2 := by
    obtain ⟨q,hq,eq⟩ := mem_image.mp (mem_product.mp hi).1
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_product.mp hi).2
    obtain ⟨hj,sml,ne⟩ := mem_filter.mp hj
    have bd : (j:ℝ)≤0.10331*exp (s*t) := le_of_lt (lt_of_not_ge (fun h=>ne (oddAxis_support rs z _ ybig j hj h)))
    rw [←eq,←ej]
    exact ⟨(by exact_mod_cast (qmem q hq).1 : (1:ℝ)≤q).trans (oddBin_mem _ q (qmem q hq).1 (qmem q hq).2).2,
      (by exact_mod_cast (show 1≤j by omega) : (1:ℝ)≤j).trans (oddBin_mem _ j (by omega) bd).2⟩
  have t0 : 0<t := by linarith
  have all := oddGrid_le_closed Q (u*t) z (exp (s*t)) v m d t (exp t/2) (exp (t/2)) (3*t) alpha
    (rayMomentCap (k*t)) (exp_pos _) d0 (by positivity) (exp_nonneg _) a0 cover big
    (uniformLog t k _ (by linarith) k1 (Nat.floor_le (exp_nonneg _)))
    (fun p=>by cases p <;> simp only [rayMomentCap] <;> positivity)
    (uniformRayMoment (k*t) (mul_nonneg k0 t0.le))
  have norm := normalize_charge v m u s (10331/100000) d t (3*t) alpha tau t (rayMomentCap (k*t)) (by norm_num)
  have closed := uniformClosed outer t u s k d alpha tau m tt k0 k1 d0 d1 a0 a1 tau0.le tau1 one two three four
  change oddNormalized v _ _ _ _ _ _ _ _ _ _ _ ≤ _ at closed
  apply all.trans
  rw [show (0.10331:ℝ)=10331/100000 by norm_num]
  have ct := norm.trans_le closed
  have c1 := (div_le_iff₀ (by positivity : 0<2*exp (t/2))).mp ct
  have c2 := (le_div_iff₀ (mul_pos tau0 t0)).mpr c1
  apply c2.trans_eq
  ring
#print axioms gridBound
end
end K1Next.Wide.RayOdd
