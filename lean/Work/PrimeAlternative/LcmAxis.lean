import PrimeAlternative.LcmSource.LcmGeometry
import LegendreP2.Proofs.H28.FreqGESeries
import LegendreP2.Proofs.H28.FreqGE58Data
import LegendreP2.Proofs.H28.FreqGEParameters
import PrimeAlternative.H28Source.QuarterCap

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

structure Profile where
  head : Array (ℕ × ℚ)
  tail : ℚ

def Profile.bin (h : Profile) (j : ℕ) : ℕ × ℚ := h.head[j]?.getD (0,h.tail)
def Profile.fee (h : Profile) (r : ℚ) :=
  (∑ j∈range h.head.size, (h.bin j).2*r^j)+h.tail*r^h.head.size/(1-r)

theorem after (h : Profile) (j : ℕ) (after : h.head.size≤j) : h.bin j=(0,h.tail) := by
  simp [Profile.bin,Array.getElem?_eq_none after]

theorem quarter (i : Fin 4) :
    (0<((geP4 i:ℝ)/4) ∧ dyadicRatio ((geP4 i:ℝ)/4) ≤ (ge58Ratio (geP4 i):ℝ) ∧ ge58Ratio (geP4 i)<1) ∧
    (0<((geQ4 i:ℝ)/4) ∧ dyadicRatio ((geQ4 i:ℝ)/4) ≤ (ge58Ratio (geQ4 i):ℝ) ∧ ge58Ratio (geQ4 i)<1) := by
  have bound (n : ℕ) (h : negQuarterTest 2 n (ge58Ratio n)=true) :
      dyadicRatio ((n:ℝ)/4) ≤ (ge58Ratio n:ℝ) := negQuarterBound 2 n _ (by decide) h
  constructor <;> refine ⟨?_,bound _ ?_,?_⟩ <;> fin_cases i <;>
    first | norm_num [geP4,geQ4,ge58Ratio] | decide +kernel
  all_goals decide +kernel

def factor (h : Profile) (i : Fin 4) := h.fee (ge58Ratio (geP4 i))/(1-ge58Ratio (geQ4 i))

def sparse (ρ u : ℝ) : Fin 4 → ℝ := ![u,ρ,u,ρ]
def scales : Fin 4 → ℝ := ![1,8/5,1,19/5]
def spatial (data : Profile) (A ρ u : ℝ) (i : Fin 4) := A*scales i*sparse ρ u i*(factor data i:ℝ)
def slope (t b rad : ℝ) (i : Fin 4) := t*b*((geQ4 i:ℝ)/4)+(2*t*rad)*((geP4 i:ℝ)/4)

theorem axis_sum (h : Profile) (D : Finset ℕ) (r : ℝ) (v : ℚ) {z : ℝ} (zp : 0≤z)
    (hp : ∀j,0≤(h.bin j).2) (tp : 0≤h.tail) (r0 : 0≤r) (upper : r≤(v:ℝ)) (v1 : v<1) :
    (∑ j∈D,(z^4*((h.bin j).2:ℝ))*r^j) ≤ z^4*(h.fee v:ℝ) := by
  have vr : (v:ℝ)<1 := by exact_mod_cast v1
  have bound := geSeries D (fun j=>((h.bin j).2:ℝ)) (h.tail:ℝ) (v:ℝ) h.head.size
    (fun j=>Rat.cast_nonneg.mpr (hp j)) (Rat.cast_nonneg.mpr tp) (r0.trans upper) vr
    (fun j hj=>by rw [after h j hj])
  have id : (h.fee v:ℝ) = geAxisSeries (fun j=>((h.bin j).2:ℝ)) (h.tail:ℝ) (v:ℝ) h.head.size := by
    simp [Profile.fee,geAxisSeries]
  rw [id]
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (pow_nonneg zp 4))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 upper j) (Rat.cast_nonneg.mpr (hp j))) (pow_nonneg zp 4)

theorem monomial (h : Profile) (P D : Finset ℕ) (T R z : ℝ) (tp : 0≤T) (rp : 0≤R) (zp : 0≤z)
    (hp : ∀j,0≤(h.bin j).2) (tail0 : 0≤h.tail) (i : Fin 4) :
    lcmGridMonomial true T R (fun j=>z^4*((h.bin j).2:ℝ)) P D ((geP4 i:ℝ)/4) ((geQ4 i:ℝ)/4) ≤
      (T^((geQ4 i:ℝ)/4)*R^((geP4 i:ℝ)/4))*(z^4*(factor h i:ℝ)) := by
  obtain ⟨⟨pp,pr,p1⟩,⟨qp,qr,q1⟩⟩ := quarter i
  have pr0 : 0≤dyadicRatio ((geP4 i:ℝ)/4) := Real.rpow_nonneg (by norm_num) _
  have qr0 : 0≤dyadicRatio ((geQ4 i:ℝ)/4) := Real.rpow_nonneg (by norm_num) _
  have size : P ⊆ range (P.sup id+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hn))
  have cap := axis_sum h D _ _ zp hp tail0 pr0 pr p1
  have h0 (j : ℕ) : 0≤z^4*((h.bin j).2:ℝ) := mul_nonneg (pow_nonneg zp 4) (Rat.cast_nonneg.mpr (hp j))
  have non := (sum_nonneg (fun j (_ : j∈D)=>mul_nonneg (h0 j) (pow_nonneg pr0 j))).trans cap
  have ge : primeGeom ((geQ4 i:ℝ)/4) (P.sup id+1) ≤ 1/(1-(ge58Ratio (geQ4 i):ℝ)) := by
    have ql : (ge58Ratio (geQ4 i):ℝ)<1 := by exact_mod_cast q1
    unfold primeGeom
    exact div_le_div₀ (by norm_num) (by linarith only [pow_nonneg qr0 (P.sup id+1)]) (sub_pos.mpr ql) (by linarith only [qr])
  rw [lcmMonomialSwap]
  apply (lcmMonomialBound T R _ _ _ P D _ tp rp qp size (fun j _=>h0 j) _ cap).trans
  have b := mul_le_mul_of_nonneg_right ge non
  have u0 : 0≤T^((geQ4 i:ℝ)/4)*R^((geP4 i:ℝ)/4) := mul_nonneg (Real.rpow_nonneg tp _) (Real.rpow_nonneg rp _)
  unfold factor
  push_cast only [Rat.cast_div,Rat.cast_sub,Rat.cast_one]
  linear_combination (mul_le_mul_of_nonneg_left b u0)

#print axioms monomial
end
end PrimeAlternative.MovingLcm

