import LegendreP2.Proofs.H28.FreqGEMonomials
import LegendreP2.Proofs.H28.FreqGESeries
import LegendreP2.Proofs.H28.FreqGEAxes
import LegendreP2.Proofs.H28.FreqGEParameters

/-! Sum the four proved single-rectangle charges over the actual bins of
the product axis and the free divisor axis. Each side has its own twelve
initial mean-square bounds and a uniform bound beyond the table. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def geGridEnvelope (f h : ℝ → ℝ) (Y L : ℝ) :=
  geFourTerms (fun p q => f p*h q) Y L 1 1 1 (51/100)

theorem fullBoxHalf (U : ℝ) (large : 100 ≤ U) :
    ((fullAxis (U/2) U).card:ℝ) ≤ (51/100)*U := by
  have nonneg : 0 ≤ U := by linarith
  have ord : ⌊U/2⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono (by linarith)
  rw [fullAxis,Nat.card_Ioc,Nat.cast_sub ord]
  linarith only [Nat.floor_le nonneg,Nat.lt_floor_add_one (U/2),large]

private theorem weightedRect (I J : Finset ℕ) (U V : ℝ) (A B : ℕ → ℝ) (p q : ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, A i*B j*(oddBoxTop U i^p*oddBoxTop V j^q)) =
      (∑ i ∈ I, A i*oddBoxTop U i^p)*(∑ j ∈ J, B j*oddBoxTop V j^q) := by
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem geSingleGrid (I J : Finset ℕ) (a b : ℕ → ℝ) (U V Y L : ℝ)
    (A B : ℕ → ℝ) (u0 : 0 < U) (v0 : 0 < V) (y0 : 0 < Y) (l0 : 0 ≤ L)
    (axesI : ∀ n ∈ I, 0 < n ∧ (n:ℝ) ≤ U) (axesJ : ∀ n ∈ J, 0 < n ∧ (n:ℝ) ≤ V)
    (big : ∀ n ∈ I, (100:ℝ) ≤ n)
    (logcap : 1+Real.log (2*V+2) ≤ L) (a0 : ∀ i, 0 ≤ A i) (b0 : ∀ j, 0 ≤ B j)
    (eI : ∀ i ∈ I.image (oddBin U), (∑ n ∈ boxFiber I (oddBin U) i, |a n|^2) ≤
      A i^2*oddBoxTop U i)
    (eJ : ∀ j ∈ J.image (oddBin V), (∑ n ∈ boxFiber J (oddBin V) j, |b n|^2) ≤
      B j^2*oddBoxTop V j) :
    ‖singleSum I J (fun n => (a n:ℂ)) (fun n => (b n:ℂ)) Y‖ ≤
      geGridEnvelope (fun p => ∑ i ∈ I.image (oddBin U), A i*oddBoxTop U i^p)
        (fun q => ∑ j ∈ J.image (oddBin V), B j*oddBoxTop V j^q) Y L := by
  let box := fun (i _j : ℕ) => SpacingBox.mk false (oddBoxTop U i/2) (oddBoxTop U i)
  have up (i : ℕ) : 0 < oddBoxTop U i := div_pos u0 (by positivity)
  have vp (j : ℕ) : 0 < oddBoxTop V j := div_pos v0 (by positivity)
  have valid (i : ℕ) (_hi : i ∈ I.image (oddBin U)) (j : ℕ) (_hj : j ∈ J.image (oddBin V)) :
      (box i j).valid (boxFiber I (oddBin U) i) (boxFiber J (oddBin V) j) := by
    change 0 < oddBoxTop U i/2 ∧ 2*(oddBoxTop U i/2) ≤ oddBoxTop U i ∧ _
    refine ⟨by have := up i; positivity, by linarith,?_⟩
    exact ⟨geFiberFull I U i axesI, fun n hn => (axesJ n (mem_filter.mp hn).1).1⟩
  have loc (i : ℕ) (hi : i ∈ I.image (oddBin U)) (j : ℕ) (hj : j ∈ J.image (oddBin V)) :
      (box i j).cost (boxFiber I (oddBin U) i) (boxFiber J (oddBin V) j) a b Y ≤
      geFourTerms (fun p q => oddBoxTop U i^p*oddBoxTop V j^q) Y L (A i) (B j) (B j) (51/100) := by
    obtain ⟨n,hn,eq⟩ := mem_image.mp hj
    have member : n ∈ boxFiber J (oddBin V) j := mem_filter.mpr ⟨hn,eq⟩
    have one : 1 ≤ oddBoxTop V j := (show (1:ℝ) ≤ n by exact_mod_cast (axesJ n hn).1).trans
      (geFiberBounds J V j axesJ n member).2
    obtain ⟨m,hm,im⟩ := mem_image.mp hi
    have bigU := (big m hm).trans (geFiberBounds I U i axesI m (mem_filter.mpr ⟨hm,im⟩)).2
    have vmax : oddBoxTop V j ≤ V := div_le_self v0.le (one_le_pow₀ (by norm_num))
    have log := (add_le_add_right (Real.log_le_log (by have := vp j; positivity)
      (by linarith : 2*oddBoxTop V j+2 ≤ 2*V+2)) 1).trans logcap
    have subcard := card_le_card (geFiberFull J V j axesJ)
    have cnt : ((boxFiber J (oddBin V) j).card:ℝ) ≤ oddBoxTop V j :=
      (Nat.cast_le.mpr subcard).trans (fullBoxCount _ (vp j).le)
    rw [← geRootMonomials _ _ _ _ _ _ _ _ (up i) (vp j) y0 l0 (a0 i) (b0 j) (b0 j) (by norm_num)]
    exact geDyadicBox _ _ _ _ _ _ _ _ _ _ _ _ (up i) one y0 l0 (by norm_num)
      (geFiberBounds J V j axesJ) log (fullBoxHalf _ bigU) (eI i hi) (eJ j hj)
      (boxFirstMoment _ _ _ _ (vp j).le (b0 j) cnt (eJ j hj))
  have bound := spacingGrid I J a b Y y0 (oddBin U) (oddBin V) box valid false
  simp only [transformWeight,Bool.false_eq_true,ite_false] at bound
  apply bound.trans
  unfold spacingBill
  apply (sum_le_sum (fun i hi => sum_le_sum (loc i hi))).trans_eq
  let F := fun (p q : ℝ) (i j : ℕ) => A i*B j*(oddBoxTop U i^p*oddBoxTop V j^q)
  have split (i j : ℕ) :
      geFourTerms (fun p q => oddBoxTop U i^p*oddBoxTop V j^q) Y L (A i) (B j) (B j) (51/100) =
        Real.sqrt (51/100)*F 1 (1/2) i j + Real.sqrt (5/2)*F (1/2) 1 i j +
        (Real.sqrt (2*L/Real.pi)/Real.sqrt Y)*F (3/2) (3/2) i j +
        (Real.sqrt (20/Real.sqrt 2)*Y^(1/4:ℝ))*F (1/4) (3/4) i j := by
    simp only [geFourTerms,F,Real.sqrt_one,mul_one]
    ring
  simp only [split,sum_add_distrib,← mul_sum]
  simp only [F,weightedRect,geGridEnvelope,geFourTerms,one_mul,Real.sqrt_one]

#print axioms geSingleGrid
end
end LegendreP2.Proofs.H28

/-! Four homogeneous terms at log cap 340. The stationary term uses
the phase at the upper endpoint later in the frequency sum. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem geFourRounded (L : GESpacingLog) (f h : ℝ → ℝ) (Y : ℝ) (hy : 0<Y)
    (fp : ∀ u, 0 ≤ f u) (hp : ∀ u, 0 ≤ h u) :
    geGridEnvelope f h Y L.logCap ≤ ∑ i : Fin 4, geCoeff i L*
      f ((geP4 i:ℝ)/4)*h ((geQ4 i:ℝ)/4)*Y^(gePhase i) := by
  have c0 : Real.sqrt (51/100) ≤ (72/100:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have c1 : Real.sqrt (5/2) ≤ (2:ℝ) := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have c2 : Real.sqrt (2*L.logCap/Real.pi) ≤ L.inverse := by
    apply Real.sqrt_le_iff.mpr ⟨L.inv0,(div_le_iff₀ Real.pi_pos).mpr ?_⟩
    exact L.bound.trans ((mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg _)).trans_eq (mul_comm ..))
  have c3 : Real.sqrt (20/Real.sqrt 2) ≤ 4 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr ?_⟩
    have xx : (5/4:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  rw [Fin.sum_univ_four]
  simp only [geGridEnvelope,geFourTerms,one_mul,mul_one,geCoeff,geP4,geQ4,gePhase,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_succ,Matrix.cons_val_fin_one,Nat.cast_ofNat,Nat.cast_one]
  change Real.sqrt (51/100)*(f 1*h (1/2)) + Real.sqrt (5/2)*(f (1/2)*h 1) +
    Real.sqrt (2*L.logCap/Real.pi)/Real.sqrt Y*(f (3/2)*h (3/2))+
    Real.sqrt (20/Real.sqrt 2)*Y^(1/4:ℝ)*(f (1/4)*h (3/4)) ≤
    (72/100)*f (4/4)*h (2/4)*Y^(0:ℝ)+2*f (2/4)*h (4/4)*Y^(0:ℝ)+
    L.inverse*f (6/4)*h (6/4)*Y^(-1/2:ℝ)+4*f (1/4)*h (3/4)*Y^(1/4:ℝ)
  rw [show (4/4:ℝ)=1 by norm_num,show (2/4:ℝ)=1/2 by norm_num,show (6/4:ℝ)=3/2 by norm_num,
    show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hy.le,← Real.sqrt_eq_rpow,Real.rpow_zero]
  have d := mul_le_mul_of_nonneg_right c0 (mul_nonneg (fp 1) (hp (1/2)))
  have a := mul_le_mul_of_nonneg_right c1 (mul_nonneg (fp (1/2)) (hp 1))
  have b := mul_le_mul_of_nonneg_right c2 (mul_nonneg (mul_nonneg (fp (3/2)) (hp (3/2)))
    (inv_nonneg.mpr (Real.sqrt_nonneg Y)))
  have c := mul_le_mul_of_nonneg_right c3 (mul_nonneg (mul_nonneg (fp (1/4)) (hp (3/4)))
    (Real.rpow_nonneg hy.le (1/4)))
  simp only [div_eq_mul_inv] at *
  linarith only [d,a,b,c]

theorem geProfileGrid (L : GESpacingLog) (I J : Finset ℕ) (a b : ℕ → ℝ) (U V Y A B : ℝ)
    (w : ℕ → ℝ) (u0 : 0<U) (v0 : 0<V) (y0 : 0<Y) (a0 : 0 ≤ A) (b0 : 0 ≤ B)
    (axesI : ∀ n ∈ I, 0<n ∧ (n:ℝ) ≤ U) (axesJ : ∀ n ∈ J, 0<n ∧ (n:ℝ) ≤ V)
    (big : ∀ n ∈ I, (100:ℝ) ≤ n)
    (logcap : 1+Real.log (2*V+2) ≤ L.logCap) (w0 : ∀ j, 0 ≤ w j) (tail : ∀ j, 12 ≤ j → w j ≤ 1)
    (eI : ∀ i ∈ I.image (oddBin U), (∑ n ∈ boxFiber I (oddBin U) i, |a n|^2) ≤
        (A*w i)^2*oddBoxTop U i)
    (eJ : ∀ j ∈ J.image (oddBin V), (∑ n ∈ boxFiber J (oddBin V) j, |b n|^2) ≤
        (B*w j)^2*oddBoxTop V j) :
    ‖singleSum I J (fun n => (a n:ℂ)) (fun n => (b n:ℂ)) Y‖ ≤
      ∑ i : Fin 4, A*B*geCoeff i L*
        (U^((geP4 i:ℝ)/4)*V^((geQ4 i:ℝ)/4)*Y^(gePhase i))*
        (geAxisSeries w 1 (dyadicRatio ((geP4 i:ℝ)/4)) 12*
         geAxisSeries w 1 (dyadicRatio ((geQ4 i:ℝ)/4)) 12) := by
  let f := fun p : ℝ => ∑ i ∈ I.image (oddBin U), (A*w i)*oddBoxTop U i^p
  let h := fun p : ℝ => ∑ j ∈ J.image (oddBin V), (B*w j)*oddBoxTop V j^p
  have fp (p : ℝ) : 0 ≤ f p := sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg a0 (w0 i)) (Real.rpow_nonneg (div_nonneg u0.le (by positivity)) p))
  have hp (p : ℝ) : 0 ≤ h p := sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg b0 (w0 j)) (Real.rpow_nonneg (div_nonneg v0.le (by positivity)) p))
  apply (geSingleGrid I J a b U V Y L.logCap (fun i => A*w i) (fun j => B*w j) u0 v0 y0
    L.log0 axesI axesJ big logcap (fun i => mul_nonneg a0 (w0 i)) (fun j => mul_nonneg b0 (w0 j)) eI eJ).trans
  apply (geFourRounded L f h Y y0 fp hp).trans
  apply sum_le_sum
  intro i _
  let p : ℝ := (geP4 i:ℝ)/4
  let q : ℝ := (geQ4 i:ℝ)/4
  have posP : 0<p := by fin_cases i <;> norm_num [p,geP4]
  have posQ : 0<q := by fin_cases i <;> norm_num [q,geQ4]
  have cf : 0 ≤ geCoeff i L := by fin_cases i <;> norm_num [geCoeff,L.inv0]
  have X : f p ≤ A*(U^p*geAxisSeries w 1 (dyadicRatio p) 12) := by
    dsimp only [f]
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (geWeightedAxis _ w 1 U p 12 w0 (by norm_num) u0.le posP tail) a0
  have Z : h q ≤ B*(V^q*geAxisSeries w 1 (dyadicRatio q) 12) := by
    dsimp only [h]
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (geWeightedAxis _ w 1 V q 12 w0 (by norm_num) v0.le posQ tail) b0
  have prod := mul_le_mul X Z (hp q) ((fp p).trans X)
  apply (show geCoeff i L*f p*h q*Y^gePhase i ≤
    geCoeff i L*(A*(U^p*geAxisSeries w 1 (dyadicRatio p) 12)*
      (B*(V^q*geAxisSeries w 1 (dyadicRatio q) 12)))*Y^gePhase i from ?_).trans_eq
  · ring
  · rw [mul_assoc (geCoeff i L) (f p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prod cf) (Real.rpow_nonneg y0.le _)

#print axioms geFourRounded
#print axioms geProfileGrid
end
end LegendreP2.Proofs.H28
