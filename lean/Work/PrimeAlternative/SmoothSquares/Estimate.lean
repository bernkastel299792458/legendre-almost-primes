import PrimeAlternative.SmoothSquares.Geometry

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset MovingLcm
noncomputable section

def entry : Fin 4→Fin 4 := ![0,1,2,1]
def shift : Fin 4→ℝ := ![0,0,-1/2,1/8]
def tag (root ρ flat mid inv high : ℝ) : Fin 4→ℝ :=
  ![root*flat,ρ*mid,root*inv,ρ*high]

theorem grid_estimate (p : Profile) (I J : Finset ℕ) {T R L X len δ A ρ root qrad mrad logcap
    f m inv high : ℝ} (lp : 0<L) (eqT : T=exp (qrad*L)) (eqR : R=exp (mrad*L))
    (eqX : X=exp L) (hp : 0<len) (dp : 0<δ)
    (ap : 0 ≤ A) (rp : 0 ≤ ρ) (qr : sqrt ρ ≤ root) (pos : ∀j,0 ≤ (p.bin j).2) (tailpos : 0 ≤ p.tail)
    (ff : (2+log (4*((1-δ)*len)/(δ*len)))/π  ≤  f)
    (mf : sqrt (5/2)*((2+log (4*((1-δ)*len)/(δ*len)))/π)  ≤  m)
    (iv : sqrt (2*logcap/π)*(3/π)  ≤  inv) (ip : 0 ≤ inv) (fp : 0 ≤ f) (mp : 0 ≤ m) (highp : 0 ≤ high)
    (hi : sqrt (20/sqrt 2)*cusp (4*((1-δ)*len)/(δ*len))*((X+len)/(π*(δ*len)))^(1/4:ℝ)  ≤  high*exp (L/8)) :
    gridBill true T R X len logcap A ρ ((1-δ)*len) (δ*len) (fun j=>(p.bin j).2) I J  ≤ 
       ∑ i : Fin 4,A*tag root ρ f m inv high i*(factor p (entry i):ℝ)*
           exp ((qrad*((geQ4 (entry i):ℝ)/4)+mrad*((geP4 (entry i):ℝ)/4)+shift i)*L) := by
  have T0 : 0<T := eqT ▸ exp_pos _
  have R0 : 0<R := eqR ▸ exp_pos _
  have X0 : 0<X := eqX ▸ exp_pos _
  have z : 0 ≤ X+len := by positivity
  rw [grid_blend _ _ _ _ _ _ _ _ _ _ _ _ T0 R0 (by positivity) z]
  let F:=lcmGridMonomial true T R (fun j=>((p.bin j).2:ℝ)) I J
  have poly (i : Fin 4) : F ((geP4 i:ℝ)/4) ((geQ4 i:ℝ)/4)  ≤ 
      (factor p i:ℝ)*exp ((qrad*((geQ4 i:ℝ)/4)+mrad*((geP4 i:ℝ)/4))*L) := by
    have v:=monomial p I J T R 1 T0.le R0.le zero_le_one pos tailpos i
    simp only [one_pow,one_mul] at v
    rw [eqT,eqR,←Real.exp_mul,←Real.exp_mul,←Real.exp_add] at v
    dsimp only [F]
    rw [eqT,eqR]
    convert v using 1 <;> ring_nf
  have fn (x y : ℝ) : 0 ≤ F x y := by
    unfold F lcmGridMonomial lcmMonomial
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    exact mul_nonneg (Rat.cast_nonneg.mpr (pos j))
      (mul_nonneg (Real.rpow_nonneg (div_nonneg R0.le (by positivity)) _) (Real.rpow_nonneg (div_nonneg T0.le (by positivity)) _))
  let e := fun i : Fin 4=>exp ((qrad*((geQ4 i:ℝ)/4)+mrad*((geP4 i:ℝ)/4))*L)
  have p0 : F 1 (1/2)  ≤  (factor p 0:ℝ)*e 0 := by convert poly 0 using 1 <;> norm_num [geP4,geQ4,e]
  have p1 : F (1/2) 1  ≤  (factor p 1:ℝ)*e 1 := by convert poly 1 using 1 <;> norm_num [geP4,geQ4,e]
  have p2 : F (3/2) (3/2)  ≤  (factor p 2:ℝ)*e 2 := by convert poly 2 using 1 <;> norm_num [geP4,geQ4,e]
  have cmp {a b h t : ℝ} (w : a ≤ b) (ab : 0 ≤ b) (hb : 0 ≤ h) (ht : h ≤ t) :
      A*a*h  ≤  A*b*t := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul w ht hb ab) ap
  have zroot := (sqrt_nonneg _).trans qr
  have e2 : 1 / sqrt X=exp (-(L/2)) := by
    rw [eqX,Real.sqrt_eq_rpow,←Real.exp_mul,Real.exp_neg,one_div];congr 2;ring
  have a0:=cmp (mul_le_mul ff qr (sqrt_nonneg _) fp)
    (mul_nonneg fp zroot) (fn _ _) p0
  have a1:=cmp (mul_le_mul_of_nonneg_right mf rp) (mul_nonneg mp rp) (fn _ _) p1
  have a2:=cmp (mul_le_mul iv qr (sqrt_nonneg _) ip)
    (mul_nonneg ip zroot) (fn _ _) p2
  have a3:=cmp (mul_le_mul_of_nonneg_right hi rp)
    (show 0 ≤ high*exp (L/8)*ρ by positivity) (fn _ _) p1
  have v2 := mul_le_mul_of_nonneg_right a2 (exp_pos (-(L/2))).le
  rw [←e2] at v2
  have exit (i : Fin 4) :
       exp ((qrad*((geQ4 (entry i):ℝ)/4)+mrad*((geP4 (entry i):ℝ)/4)+shift i)*L) =
         e (entry i)*exp (shift i*L) := by dsimp only [e];rw [add_mul,exp_add]
  simp_rw [exit]
  change blend F X len logcap A ρ ((1-δ)*len) (δ*len)  ≤  _
  simp only [Fin.sum_univ_succ]
  change _  ≤  A*(root*f)*(factor p 0:ℝ)*(e 0*exp (0*L))+
    (A*(ρ*m)*(factor p 1:ℝ)*(e 1*exp (0*L))+
    (A*(root*inv)*(factor p 2:ℝ)*(e 2*exp ((-1/2)*L))+
    (A*(ρ*high)*(factor p 1:ℝ)*(e 1*exp ((1/8)*L))+0)))
  rw [show (-1/2:ℝ)*L= -(L/2) by ring,←e2]
  simp only [zero_mul,exp_zero,mul_one,add_zero,blend]
  rw [show (1/8:ℝ)*L=L/8 by ring]
  linear_combination a0 + a1 + v2 + a3

#print axioms grid_estimate
end
end PrimeAlternative.SmoothSquares

