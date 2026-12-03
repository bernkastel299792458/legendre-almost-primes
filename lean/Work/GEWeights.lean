import SmoothPriceCusp
import LegendreP2.Proofs.H28.FreqGEAxes

namespace ClosedCusp
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs H28 G28
open scoped BigOperators
noncomputable section

/-- Fiber of the same modulus axes and bins used by H28. -/
def geBox (I J : Finset ℕ) (U V : ℝ) (i j : ℕ) (hu : 0 < U) (hv : 0 < V)
    (hi : ∀ u ∈ I, 0 < u ∧ (u:ℝ) ≤ U) (hj : ∀ v ∈ J, 0 < v ∧ (v:ℝ) ≤ V) : FourierBox where
  left := boxFiber I (oddBin U) i
  right := boxFiber J (oddBin V) j
  u₀ := oddBoxTop U i/2
  u₁ := oddBoxTop U i
  v₀ := oddBoxTop V j/2
  v₁ := oddBoxTop V j
  hu := by unfold oddBoxTop; positivity
  hv := by unfold oddBoxTop; positivity
  u_order := by unfold oddBoxTop; exact div_le_self (by positivity) (by norm_num)
  v_order := by unfold oddBoxTop; exact div_le_self (by positivity) (by norm_num)
  u_mem := fun u h => ⟨(geFiberBounds I U i hi u h).1.le,(geFiberBounds I U i hi u h).2⟩
  v_mem := fun v h => ⟨(geFiberBounds J V j hj v h).1.le,(geFiberBounds J V j hj v h).2⟩

def cuspCoeff (R : ℝ) := (16/3 - 16/(5*R^(1/4:ℝ))) / Real.pi
def discount (i : ℕ) : ℝ := ((2:ℝ)^i)^(-(1/4):ℝ)
def stationary (b : FourierBox) (l s : ℝ) := ∑' k : ℕ, ((k:ℝ)+1)^(1/4:ℝ)*smoothPrice b (k+1) l s

theorem coefficient_nonneg {R : ℝ} (hr : 1 ≤ R) : 0 ≤ cuspCoeff R := by
  have hq : 1 ≤ R^(1/4:ℝ) := Real.one_le_rpow hr (by norm_num)
  have h := div_le_self (show 0 ≤ (16/5:ℝ) by norm_num) hq
  rw [div_div] at h
  exact div_nonneg (by linarith) Real.pi_pos.le

theorem discount_antitone : Antitone discount := by
  intro i j hij
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) hij) (by norm_num)

/-- Substitution of m=g*e²*(qa)*b cancels e entirely in the high-frequency
parameter, and leaves g to the power -1/4. -/
theorem high_ge {s Q rad g e : ℝ} (hs : 0 < s) (hQ : 0 < Q) (hr : 0 < rad)
    (hg : 0 < g) (he : 0 < e) (i j : ℕ) :
    ((oddBoxTop (Q*rad/(g*e)) i * oddBoxTop (rad/(g*e)) j) /
      (Real.pi*(s/(g*e^2))))^(1/4:ℝ) =
    (Q*rad^2/(Real.pi*s))^(1/4:ℝ)*g^(-(1/4):ℝ)*discount i*discount j := by
  have h0 : (oddBoxTop (Q*rad/(g*e)) i * oddBoxTop (rad/(g*e)) j) /
      (Real.pi*(s/(g*e^2))) = (Q*rad^2/(Real.pi*s))/g/(2:ℝ)^i/(2:ℝ)^j := by
    unfold oddBoxTop
    field_simp
  rw [h0]
  unfold discount
  let t := Q*rad^2/(Real.pi*s)
  change (t/g/((2:ℝ)^i)/((2:ℝ)^j))^(1/4:ℝ) = _
  have ht : 0 < t := by dsimp [t]; positivity
  rw [Real.div_rpow (show 0 ≤ t/g/((2:ℝ)^i) by positivity) (show 0 ≤ (2:ℝ)^j by positivity),
      Real.div_rpow (show 0 ≤ t/g by positivity) (show 0 ≤ (2:ℝ)^i by positivity),
      Real.div_rpow ht.le hg.le]
  simp only [Real.rpow_neg hg.le,Real.rpow_neg (by positivity : (0:ℝ) ≤ 2^i),
    Real.rpow_neg (by positivity : (0:ℝ) ≤ 2^j),div_eq_mul_inv]
  rfl
theorem ge_box_price {Q rad g e l s : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hQ : 0 < Q)
    (hr : 0 < rad) (hg : 0 < g) (he : 0 < e) (I J : Finset ℕ) (i j : ℕ)
    (hi : ∀ u ∈ I, 0 < u ∧ (u:ℝ) ≤ Q*rad/(g*e))
    (hj : ∀ v ∈ J, 0 < v ∧ (v:ℝ) ≤ rad/(g*e)) :
    let b := geBox I J (Q*rad/(g*e)) (rad/(g*e)) i j (by positivity) (by positivity) hi hj
    stationary b (l/(g*e^2)) (s/(g*e^2)) ≤
      cuspCoeff (4*l/s) * (Q*rad^2/(Real.pi*s))^(1/4:ℝ)*g^(-(1/4):ℝ)*discount i*discount j := by
  intro b
  have hden : 0 < g*e^2 := by positivity
  have u : b.u₁ ≤ 2*b.u₀ := by dsimp [b,geBox]; linarith
  have v : b.v₁ ≤ 2*b.v₀ := by dsimp [b,geBox]; linarith
  have h := (dyadic_smoothPrice_cusp b (div_pos hs hden)
    (div_le_div_of_nonneg_right hsl hden.le) u v).2
  have ratio : 4*(l/(g*e^2))/(s/(g*e^2)) = 4*l/s := by field_simp
  rw [ratio] at h
  change _ ≤ cuspCoeff (4*l/s) * (((oddBoxTop _ i)*(oddBoxTop _ j))/(Real.pi*(s/(g*e^2))))^(1/4:ℝ) at h
  rw [high_ge hs hQ hr hg he] at h
  exact h.trans_eq (by ring)

/-- The finite product grid may be charged to the top of each group,
even for different positive weights on the two axes. -/
theorem grouped_axes {I J : Finset ℕ} {w v : ℕ → ℝ} {F : ℕ → ℕ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (wi : ∀ i ∈ I, 0 ≤ w i) (vj : ∀ j ∈ J, 0 ≤ v j)
    (α β : ℕ → ℕ) (ai : ∀ i ∈ I, α i ≤ i) (bj : ∀ j ∈ J, β j ≤ j)
    (localBill : ∀ i ∈ I, ∀ j ∈ J, F i j ≤ C*discount i*discount j) :
    (∑ i ∈ I, ∑ j ∈ J, w i*v j*F i j) ≤
      C*(∑ i ∈ I, w i*discount (α i))*(∑ j ∈ J, v j*discount (β j)) := by
  have terms : (∑ i ∈ I, ∑ j ∈ J, (C*(w i*discount (α i)))*(v j*discount (β j))) =
      C*(∑ i ∈ I, w i*discount (α i))*(∑ j ∈ J, v j*discount (β j)) := by
    rw [mul_assoc, sum_mul_sum]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  apply le_trans _ terms.le
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have di : 0 ≤ discount i := by unfold discount; positivity
  have dj : 0 ≤ discount j := by unfold discount; positivity
  have dA : 0 ≤ discount (α i) := by unfold discount; positivity
  have inc := mul_le_mul (discount_antitone (ai i hi)) (discount_antitone (bj j hj)) dj dA
  have f := (localBill i hi j hj).trans <|
    calc C*discount i*discount j = C*(discount i*discount j) := by ring
         _ ≤ C*(discount (α i)*discount (β j)) := mul_le_mul_of_nonneg_left inc hC
  have h := mul_le_mul_of_nonneg_left f (mul_nonneg (wi i hi) (vj j hj))
  convert h using 1 <;> ring

end
end ClosedCusp


