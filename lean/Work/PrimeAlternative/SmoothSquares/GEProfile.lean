import PrimeAlternative.SmoothSquares.GEBox
import PrimeAlternative.SmoothSquares.Estimate
import PrimeAlternative.H28Source.FreqGETransform

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset Q6 S8SmoothMoments
noncomputable section

def geFees (X h L l s : ℝ) : Fin 4→ℝ :=
  ![sqrt (51/100)*((2+log (4*l/s))/π),sqrt (5/2)*((2+log (4*l/s))/π),
    sqrt (2*L/π)*(3/π)/sqrt X,sqrt (20/sqrt 2)*cusp (4*l/s)*((X+h)/(π*s))^(1/4:ℝ)]

def firstPower (i : Fin 4) : ℝ := (geP4 (entry i):ℝ)/4
def secondPower (i : Fin 4) : ℝ := (geQ4 (entry i):ℝ)/4

theorem ge_box_eval {U V X h L A B l s : ℝ} (up : 0<U) (vp : 0<V) (sp : 0<s) (xp : 0 ≤ X+h) :
    boxCharge (geEndpointBill (coeff U V L A B B (51/100)) X h) U V l s =
      ∑ i : Fin 4,geFees X h L l s i*((A*U^firstPower i)*(B*V^secondPower i)) := by
  have g:=quarter_geometry U V (X+h) s up vp xp sp
  norm_num [Fin.sum_univ_succ,boxCharge,geEndpointBill,coeff,geFees,firstPower,secondPower,
    geP4,geQ4,entry] at *
  linear_combination (A*B*(sqrt 20/sqrt (sqrt 2))*cusp (4*l/s))*g

private theorem matrix (I J : Finset ℕ) (a b : Fin 4→ℕ→ℝ) (c : Fin 4→ℝ) :
    (∑ i∈I,∑ j∈J,∑ k,c k*(a k i*b k j)) =
      ∑ k,c k*((∑ i∈I,a k i)*(∑ j∈J,b k j)) := by
  have inner (i) : (∑ j∈J,∑ k,c k*(a k i*b k j))=∑ k,∑ j∈J,c k*(a k i*b k j) := sum_comm
  simp_rw [inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_mul_sum]
  simp only [mul_sum]

theorem ge_grid_eval (I J : Finset ℕ) (T R X h L l s : ℝ) (A B : ℕ→ℝ)
    (tp : 0<T) (rp : 0<R) (sp : 0<s) (xp : 0 ≤ X+h) :
    energyGrid I J T R X h L l s A B =
      ∑ k,geFees X h L l s k*
        ((∑ i∈I,A i*oddBoxTop T i^firstPower k)*(∑ j∈J,B j*oddBoxTop R j^secondPower k)) := by
  have loc (i j : ℕ) := ge_box_eval (U:=oddBoxTop T i) (V:=oddBoxTop R j) (A:=A i) (B:=B j) (L:=L) (l:=l)
    (div_pos tp (by positivity)) (div_pos rp (by positivity)) sp xp
  dsimp only [energyGrid]
  simp_rw [loc]
  apply matrix

theorem profile_grid (I J : Finset ℕ) {U V X h L l s A B : ℝ} (w : ℕ→ℝ)
    (up : 0<U) (vp : 0<V) (sp : 0<s) (xp : 0 ≤ X+h) (ap : 0 ≤ A) (bp : 0 ≤ B)
    (wp : ∀j,0 ≤ w j) (tail : ∀ j,12 ≤ j → w j ≤ 1)
    (fpos : ∀ i,0 ≤ geFees X h L l s i) :
    energyGrid I J U V X h L l s (fun i=>A*w i) (fun j=>B*w j)  ≤ 
      ∑ k,geFees X h L l s k*((A*B)*(U^firstPower k*V^secondPower k))*
        (geAxisSeries w 1 (dyadicRatio (firstPower k)) 12*geAxisSeries w 1 (dyadicRatio (secondPower k)) 12) := by
  rw [ge_grid_eval _ _ _ _ _ _ _ _ _ _ _ up vp sp xp]
  apply sum_le_sum
  intro k _
  have pp : 0<firstPower k := by fin_cases k <;> norm_num [firstPower,entry,geP4]
  have qp : 0<secondPower k := by fin_cases k <;> norm_num [secondPower,entry,geQ4]
  have axis (D : Finset ℕ) (T a q : ℝ) (tp : 0<T) (ap : 0 ≤ a) (qp : 0<q) :
      (∑ i∈D,(a*w i)*oddBoxTop T i^q)  ≤  a*(T^q*geAxisSeries w 1 (dyadicRatio q) 12) := by
    simp only [mul_assoc,←mul_sum]
    exact mul_le_mul_of_nonneg_left (geWeightedAxis _ w 1 T q 12 wp (by norm_num) tp.le qp tail) ap
  have aa:=axis I U A _ up ap pp
  have bb:=axis J V B _ vp bp qp
  have pI : 0  ≤  ∑ i∈I, A*w i*oddBoxTop U i^firstPower k :=
    sum_nonneg fun i _=>mul_nonneg (mul_nonneg ap (wp _)) (Real.rpow_nonneg (div_nonneg up.le (by positivity)) _)
  have pJ : 0  ≤  ∑ j∈J, B*w j*oddBoxTop V j^secondPower k :=
    sum_nonneg fun j _=>mul_nonneg (mul_nonneg bp (wp _)) (Real.rpow_nonneg (div_nonneg vp.le (by positivity)) _)
  have cap:=mul_le_mul_of_nonneg_left (mul_le_mul aa bb pJ (pI.trans aa)) (fpos k)
  exact cap.trans_eq (by ring)

#print axioms profile_grid
end
end PrimeAlternative.SmoothSquares

