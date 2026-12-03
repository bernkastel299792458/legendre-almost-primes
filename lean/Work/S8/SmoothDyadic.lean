import S8.SmoothSpatial

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Q6 G28 H28 Finset
noncomputable section
set_option maxHeartbeats 0

theorem log_axis_cap (U V n δ h : ℝ) (up : 1≤U) (vp : 0<V) (np : 1≤n)
    (dc : 1/10≤δ) (hi : log n ≤ h) (hp : 23≤h) :
    sqrt (poisson (12*(n^2/2+n)/(U^2*V)) (U*V/(π*(δ*n)))) ≤ h := by
  have u0 : 0<U := by linarith
  have n0 : 0<n := by linarith
  have d0 : 0<δ := by linarith
  have id : U*V/(π*(δ*n))*(12*(n^2/2+n)/(U^2*V)) = 12*(n/2+1)/(π*δ*U) := by
    field_simp
    <;> ring
  have pd : 1/10 ≤ π*δ*U := by
    calc (1/10:ℝ) ≤ 1*δ*U := by nlinarith only [dc, mul_le_mul_of_nonneg_left up d0.le]
         _ ≤ _ := by gcongr; linarith only [Real.pi_gt_three]
  have rough : 12*(n/2+1)/(π*δ*U) ≤ 180*n := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left pd n0.le,np]
  have big : 2+12*(n/2+1)/(π*δ*U) ≤ 200*n := by linarith only [rough,np]
  have lg := Real.log_le_log (show 0<2+12*(n/2+1)/(π*δ*U) by positivity) big
  rw [Real.log_mul (by norm_num) n0.ne'] at lg
  have le : log 200 ≤ 199 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200)]
  have non : 0 ≤ log (2+12*(n/2+1)/(π*δ*U)) := by
    apply Real.log_nonneg
    have h : 0≤12*(n/2+1)/(π*δ*U) := by positivity
    linarith only [h]
  have c : 3/π≤1 := (div_le_one Real.pi_pos).mpr Real.pi_gt_three.le
  apply (Real.sqrt_le_iff).mpr
  constructor
  · linarith
  · unfold poisson
    rw [id]
    nlinarith only [mul_le_mul_of_nonneg_right c non,lg,le,hi,sq_nonneg (h-12),hp]

theorem spatial_sum (Q D : Finset ℕ) (T B : ℝ) (depth : ℕ) (outer : Bool) (c : SpatialCoefficients)
    (qh : Q ⊆ range depth) (tp : 0<T) (bp : 0<B)
    (a : 0≤c.diagonal) (b : 0≤c.linear) (w : 0≤c.inverse) :
    (∑ ij ∈ Q ×ˢ D, c.bill (fun p q=> oriented outer (axisMonomial p q)
      (oddBoxTop T ij.1) (oddBoxTop B ij.2))) ≤ c.bill (oriented outer (axisTotal T B depth)) := by
  have mono (p q : ℝ) (pp : 0<p) (qp : 0<q) :
      (∑ ij ∈ Q ×ˢ D, oriented outer (axisMonomial p q) (oddBoxTop T ij.1) (oddBoxTop B ij.2)) ≤
        oriented outer (axisTotal T B depth) p q := by
    cases outer
    · simpa only [oriented,Bool.false_eq_true,ite_false,axisMonomial,mul_comm (oddBoxTop B _ ^ p),axisTotal]
        using dyadic_grid_sum Q D T B q p depth qh tp.le bp.le qp pp
    · exact dyadic_grid_sum Q D T B p q depth qh tp.le bp.le pp qp
  simp only [SpatialCoefficients.bill,sum_add_distrib,←mul_sum]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mono _ _ (by norm_num) (by norm_num)) a)
    (mul_le_mul_of_nonneg_left (mono _ _ (by norm_num) (by norm_num)) b))
    (mul_le_mul_of_nonneg_left (mono _ _ (by norm_num) (by norm_num)) w)

def treeCoefficients (outer : Bool) (d L X n s M P : ℝ) :=
  if outer then coefficients d (33/128) (33/128) L X n s M P
  else coefficients (33/128) d (33/128) L X n s M P

theorem fee_grid (Q : Finset ℕ) (x z Y : ℝ) (depth : ℕ) (outer : Bool) (d L α δ P : ℝ) (n : ℕ)
    (yp : 0<Y) (nn : 1≤n) (dp : 0≤d) (lp : 0≤L) (ap : 0≤α)
    (dc : 1/10≤δ) (dh : δ≤1/2) (hi : log n ≤ P) (ph : 23≤P)
    (qh : Q.image (oddBin (exp x)) ⊆ range depth)
    (large : ∀ ij∈treeIndices Q (exp x) z Y,
      1≤oddBoxTop (exp x) ij.1 ∧ 1≤oddBoxTop (0.10331*Y) ij.2) :
    treeSmoothCharge Q x z Y outer d L α δ n ≤
    2*α*(treeCoefficients outer d L ((n:ℝ)^2/2) n (δ*n) ((2+log (4*(1-δ)/δ))/π) P).bill
      (oriented outer (axisTotal (exp x) (0.10331*Y) depth)) := by
  let T := exp x
  let B := 0.10331*Y
  let U (i : ℕ×ℕ) := oddBoxTop T i.1
  let V (i : ℕ×ℕ) := oddBoxTop B i.2
  let l := (1-δ)*n
  let s := δ*n
  let M := (2+log (4*(1-δ)/δ))/π
  let X := (n:ℝ)^2/2
  let c := treeCoefficients outer d L X n s M P
  let K (i : ℕ×ℕ) := U i*V i/(π*s)
  let ids := treeIndices Q T z Y
  have np : 0<(n:ℝ) := by exact_mod_cast nn
  have nr : 1≤(n:ℝ) := by exact_mod_cast nn
  have dd : 0<δ := by linarith
  have sp : 0<s := mul_pos dd np
  have up (i) : 0<U i := div_pos (exp_pos _) (by positivity)
  have vp (i) : 0<V i := div_pos (by dsimp [B]; positivity) (by positivity)
  have mid : (2+log (4*l/s))/π=M := by
    have e : 4*l/s=4*(1-δ)/δ := by dsimp [l,s]; field_simp
    rw [e]
  have m0 : 0≤M := by
    dsimp [M]
    have h := Real.log_nonneg (show 1≤4*(1-δ)/δ from (one_le_div dd).mpr (by linarith))
    positivity
  have p0 : 0≤P := by linarith
  have xp : 0<X := by dsimp [X]; positivity
  have non : 0≤c.diagonal ∧ 0≤c.linear ∧ 0≤c.inverse := by
    cases outer <;> dsimp [c,treeCoefficients,coefficients,fourthMass]
      <;> constructor <;> first | positivity | constructor <;> positivity
  have loc (i) (h : i∈ids) :
      (treeRates outer (U i) (V i) d L α X n (K i)).total (U i) (V i) l s ≤
        α*c.bill (fun p q => oriented outer (axisMonomial p q) (U i) (V i)) := by
    obtain ⟨u,v⟩ := large i h
    have mm := mid.ge.trans' m0
    cases outer
    · have f := local_spatial (V i) (U i) (33/128) d (33/128) L X n α l s P (vp i) (up i) dp xp np.le ap sp mm
        (log_axis_cap _ _ _ _ _ v (up i) nr dc hi ph)
      rw [mid, mul_comm (V i) (U i)] at f
      simpa only [c,treeRates,treeCoefficients,oriented,Bool.false_eq_true,ite_false,K,Rates.total,mul_comm (U i) (V i)] using f
    · have f := local_spatial (U i) (V i) d (33/128) (33/128) L X n α l s P (up i) (vp i) (by norm_num) xp np.le ap sp mm
        (log_axis_cap _ _ _ _ _ u (vp i) nr dc hi ph)
      rw [mid] at f
      exact f
  have box := grid_closed Q x z Y outer d L α δ n K yp dp lp ap dd dh
    (fun i _ => div_pos (mul_pos (up i) (vp i)) (mul_pos pi_pos sp)) nn
  apply box.trans
  let F (i : ℕ×ℕ) := c.bill (fun p q=>oriented outer (axisMonomial p q) (U i) (V i))
  calc
    gridBill Q x z Y outer d L α δ n K ≤ ∑ i ∈ ids, (2*α)*F i := by
      apply sum_le_sum
      intro i h
      exact (mul_le_mul_of_nonneg_left (loc i h) (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp [F];ring)
    _ = (2*α)*∑ i∈ids, F i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (spatial_sum _ _ T B depth outer c qh (exp_pos _)
      (by dsimp [B]; positivity) non.1 non.2.1 non.2.2) (by positivity)

#print axioms log_axis_cap
#print axioms spatial_sum
#print axioms fee_grid
end
end LegendreP2.Proofs.S8SmoothMoments
