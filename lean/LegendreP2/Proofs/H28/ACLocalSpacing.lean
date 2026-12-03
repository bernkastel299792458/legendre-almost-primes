import LegendreP2.Proofs.H28.ACCorrelation

/-! S7 FOURIER_PROOF §3. Dyadic spacing for general integer axes,
including the lcm coefficient and its absolute value. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

private theorem reciprocalRange {v V : ℝ} (hV : 0 < V) (lo : V/2 < v) (hi : v ≤ V) :
    1/V ≤ v⁻¹ ∧ v⁻¹ ≤ 2/V := by
  have hv : 0 < v := by linarith
  constructor
  · simpa [one_div] using one_div_le_one_div_of_le hv hi
  · rw [inv_eq_one_div,div_le_div_iff₀ hv hV]
    linarith

theorem spacingPair {U V Y v w : ℝ} (hU : 0 < U) (hV : 0 < V) (hY : 0 < Y)
    (vLo : V/2 < v) (vHi : v ≤ V) (wLo : V/2 < w) (wHi : w ≤ V) (ne : v ≠ w) :
    spacingPrice (U/2) U (Y*|v⁻¹-w⁻¹|) ≤
      5/2 + (U^2*V^2/(Real.pi*Y))*(1/|v-w|) +
      (20/Real.sqrt 2)*Real.sqrt (Y/(U*V)) := by
  obtain ⟨v1,v2⟩ := reciprocalRange hV vLo vHi
  obtain ⟨w1,w2⟩ := reciprocalRange hV wLo wHi
  have hv : 0 < v := by linarith
  have hw : 0 < w := by linarith
  let G := Y*|v⁻¹-w⁻¹|
  have gap : |v⁻¹-w⁻¹| = |v-w|/(v*w) := by
    rw [show v⁻¹-w⁻¹ = (w-v)/(v*w) by field_simp,abs_div,abs_of_pos (mul_pos hv hw),abs_sub_comm]
  have hd : 0 < |v-w| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have g0 : 0 < G := by dsimp [G]; rw [gap]; positivity
  have g1 : G ≤ Y/V := by
    simp only [div_eq_mul_inv,one_mul] at v1 v2 w1 w2
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hY.le
    exact abs_le.mpr ⟨by linarith only [v1,w2],by linarith only [v2,w1]⟩
  have middle : 1/(Real.pi*(G/U^2)) ≤ U^2*V^2/(Real.pi*Y)*(1/|v-w|) := by
    calc
      _ = U^2*(v*w)/(Real.pi*Y)*(1/|v-w|) := by
        dsimp [G]; rw [gap]; field_simp [Real.pi_ne_zero] <;> ring
      _ ≤ _ := by
        have vw : v*w ≤ V^2 := (mul_le_mul vHi wHi hw.le hV.le).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left vw (sq_nonneg _)) (mul_pos Real.pi_pos hY).le) (by positivity)
  have stationary : 5*(G/(U/2)^2)/Real.sqrt (2*G/U^3) =
      (20/Real.sqrt 2)*Real.sqrt (G/U) := by
    have hS := Real.mul_self_sqrt hU.le
    have hG := Real.mul_self_sqrt g0.le
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),Real.sqrt_div g0.le,
      show U^3=U^2*U by ring,Real.sqrt_mul (sq_nonneg U),Real.sqrt_sq hU.le]
    field_simp
    nlinarith only [hS,hG]
  have sq : Real.sqrt (G/U) ≤ Real.sqrt (Y/(U*V)) := by
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right g1 hU.le).trans_eq (by ring)
  unfold spacingPrice
  change 5/2+min (1/(Real.pi*(G/U^2))) _ + 5*(G/(U/2)^2)/Real.sqrt (2*G/U^3) ≤ _
  rw [stationary]
  exact add_le_add (add_le_add le_rfl ((min_le_left _ _).trans middle))
    (mul_le_mul_of_nonneg_left sq (by positivity))

theorem weightedSpacingBill (I J : Finset ℕ) (a b : ℕ → ℝ) (U V Y : ℝ)
    (hU : 0 < U) (hV : 1 ≤ V) (hY : 0 < Y)
    (axis : ∀ v ∈ J, V/2 < (v:ℝ) ∧ (v:ℝ) ≤ V) :
    spacingNorm I J a b (U/2) U Y ≤
      Real.sqrt ((∑ i ∈ I, |a i|^2) *
        (((fullAxis (U/2) U).card:ℝ)*(∑ v ∈ J, |b v|^2) +
          (5/2+(20/Real.sqrt 2)*Real.sqrt (Y/(U*V)))*(∑ v ∈ J, |b v|)^2 +
          (U^2*V^2/(Real.pi*Y))*(∑ v ∈ J, |b v|^2)*(2*(1+Real.log (2*V+2))))) := by
  let M : ℝ := (fullAxis (U/2) U).card
  let P : ℝ := 5/2+(20/Real.sqrt 2)*Real.sqrt (Y/(U*V))
  let Z := U^2*V^2/(Real.pi*Y)
  have P0 : 0 ≤ P := by dsimp [P]; positivity
  have Z0 : 0 ≤ Z := by dsimp [Z]; positivity
  have loc (v : ℕ) (hv : v ∈ J) (w : ℕ) (hw : w ∈ J) :
      (if v = w then M else spacingPrice (U/2) U (Y*|(v:ℝ)⁻¹-(w:ℝ)⁻¹|)) ≤
      (if v = w then M else 0) + P + Z*(1/|(v:ℝ)-w|) := by
    by_cases eq : v = w
    · simp [eq,P0]
    · have num := spacingPair hU (by linarith : 0<V) hY (axis v hv).1 (axis v hv).2
        (axis w hw).1 (axis w hw).2 (by exact_mod_cast eq)
      simp only [if_neg eq,zero_add]
      dsimp [P,Z]; linarith only [num]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun i _ => sq_nonneg _))
  have fee := sum_le_sum (s:=J) (fun v hv => sum_le_sum (s:=J) (fun w hw =>
    mul_le_mul_of_nonneg_left (loc v hv w hw) (mul_nonneg (abs_nonneg (b v)) (abs_nonneg (b w)))))
  apply fee.trans
  let H := 2*(1+Real.log (2*V+2))
  have harm := harmonicCorrelation J b H (fun v hv => fullRowHarmonic V hV J axis v hv)
  calc
    _ = M*(∑ v ∈ J, |b v|^2) + P*(∑ v ∈ J, |b v|)^2 +
      Z*(∑ v ∈ J, ∑ w ∈ J, |b v| * |b w| * (1/|(v:ℝ)-w|)) := by
      simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,sum_mul,mul_sum,pow_two]
      congr 1
      congr 1
      · apply sum_congr rfl
        intro v hv
        rw [if_pos hv]
        ring
      · apply sum_congr rfl
        intro v _
        apply sum_congr rfl
        intro w _
        ring
      · apply sum_congr rfl
        intro v _
        apply sum_congr rfl
        intro w _
        ring
    _ ≤ _ := by dsimp only [M,P,Z,H] at *; linarith only [mul_le_mul_of_nonneg_left harm Z0]

#print axioms spacingPair
#print axioms weightedSpacingBill
end
end LegendreP2.Proofs.H28
