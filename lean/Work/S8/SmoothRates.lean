import S8.SmoothMass

namespace LegendreP2.Proofs.S8SmoothMoments
open Real MeasureTheory Q6 G28
open private smoothRate_le from LegendreP2.Proofs.Q6.SmoothTreeGrid
noncomputable section

def weight (U V l s : ℝ) (i : ℕ) := smoothRate (U/2) (V/2) U V (i+1) l s

theorem weight_summable (U V l s a : ℝ) (u0 : 0<U) (v0 : 0<V) (l0 : 0≤l) (s0 : 0<s)
    (a1 : a<1) : Summable (fun i : ℕ => ((i+1:ℕ):ℝ)^a * weight U V l s i) := by
  let B := U*V/(π^2*s)
  have powers : Summable (fun i : ℕ => ((i+1:ℕ):ℝ)^(a-2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (smoothRate_nonneg _ _ _ _ _ _ _ (by positivity) (by positivity) l0 s0.le)) _ (powers.mul_left B)
  intro i
  have pos : 0<((i+1:ℕ):ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_left (smoothRate_le U V (i+1) l s u0 v0 (by omega) s0)
    (Real.rpow_nonneg pos.le a)).trans_eq
  change _=B*((i+1:ℕ):ℝ)^(a-2)
  rw [Real.rpow_sub pos,Real.rpow_two]
  dsimp [B]
  ring

theorem inverse_mass (U V l s : ℝ) (u0 : 0<U) (v0 : 0<V) (l0 : 0≤l) (s0 : 0<s) :
    ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-1/2:ℝ)* weight U V l s i ≤ 3/π := by
  have p : Summable (fun i : ℕ => ((i+1:ℕ):ℝ)^(-3/2:ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have z : ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-3/2:ℝ) ≤ 3 := by
    rw [p.tsum_eq_zero_add]
    have t := power_tail 1 (by decide) (1/2) (by norm_num)
    norm_num [tail] at t ⊢
    linarith
  have bound (i : ℕ) : ((i+1:ℕ):ℝ)^(-1/2:ℝ)*weight U V l s i ≤ (1/π)*((i+1:ℕ):ℝ)^(-3/2:ℝ) := by
    let k : ℕ := i+1
    have kp : 0<(k:ℝ) := by dsimp [k]; positivity
    have cap : weight U V l s i ≤ 1/(π*k) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    apply (mul_le_mul_of_nonneg_left cap (Real.rpow_nonneg kp.le _)).trans_eq
    change (k:ℝ)^(-1/2:ℝ)*(1/(π*k))=(1/π)*(k:ℝ)^(-3/2:ℝ)
    rw [show (-3/2:ℝ)= -1/2-1 by ring,Real.rpow_sub_one kp.ne']
    ring
  apply ((weight_summable U V l s _ u0 v0 l0 s0 (by norm_num)).tsum_le_tsum bound (p.mul_left (1/π))).trans
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ)≤1/π)).trans_eq (by ring)

/-- A logarithmic Poisson factor costs one extra positive moment, at a freely chosen scale. -/
theorem poisson_log (C K k e : ℝ) (c0 : 0≤C) (k0 : 0<K) (kp : 0<k) (ep : 0<e) :
    log (2+k*C) ≤ log (2+K*C)+(k/K)^e/e := by
  have extra : 0≤(k/K)^e/e := by positivity
  by_cases below : k≤K
  · exact (log_le_log (by positivity) (by gcongr)).trans (le_add_of_nonneg_right extra)
  · have dom : 2+k*C ≤ (2+K*C)*(k/K) := by
      rw [← mul_div_assoc, le_div_iff₀ k0]
      nlinarith only [le_of_not_ge below]
    apply (log_le_log (by positivity) dom).trans
    rw [log_mul (show 0<(2+K*C) by positivity).ne' (div_pos kp k0).ne']
    exact add_le_add le_rfl (Real.log_le_rpow_div (div_pos kp k0).le ep)

theorem sqrt_tangent (v P err : ℝ) (vp : 0≤v) (pp : 0<P) (ve : v≤P+err) :
    sqrt v ≤ sqrt P + err/(2*sqrt P) := by
  have sp := Real.sqrt_pos.mpr pp
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith only [Real.sq_sqrt vp,Real.sq_sqrt pp.le,sq_nonneg (sqrt v-sqrt P),ve]

def poisson (C K : ℝ) := 4+3/π*log (2+K*C)
def logQuarter (C K : ℝ) := (6/π)/(sqrt (poisson C K)*K^(1/4:ℝ))

theorem poisson_quarter (C K k : ℝ) (c0 : 0≤C) (k0 : 0<K) (kp : 0<k) :
    sqrt (poisson C k) ≤ sqrt (poisson C K)+ logQuarter C K*k^(1/4:ℝ) := by
  have p (z : ℝ) (zp : 0<z) : 0<poisson C z := by
    unfold poisson
    have h := Real.log_nonneg (show 1 ≤ 2+z*C by linarith only [mul_nonneg zp.le c0])
    positivity
  have slope := mul_le_mul_of_nonneg_left (poisson_log C K k (1/4) c0 k0 kp (by norm_num)) (by positivity : 0≤3/π)
  have h : poisson C k ≤ poisson C K+(3/π)*((k/K)^(1/4:ℝ)/(1/4)) := by
    unfold poisson
    linarith only [slope]
  apply (sqrt_tangent _ _ _ (p k kp).le (p K k0) h).trans_eq
  unfold logQuarter
  rw [Real.div_rpow kp.le k0.le]
  ring

structure Rates where
  flat : ℝ
  inverse : ℝ
  cusp : ℝ

def oddRates (U V a b η L X H K : ℝ) : Rates :=
  let C := 12*(X+H)/(U^2*V)
  let F := b*sqrt a*sqrt U*V
  ⟨sqrt (a*η*b)*U*sqrt V + F*sqrt (poisson C K),
   sqrt (a*b*L/(2*π))*(U*V)^(3/2:ℝ)/sqrt X,
   F*logQuarter C K +
     4*(2/π)^(1/4:ℝ)*sqrt a*b*U^(1/4:ℝ)*V^(3/4:ℝ)*(X+H)^(1/4:ℝ)⟩

/-- The three coefficient bounds are uniform in every positive Fourier frequency. -/
theorem odd_rates (U V a b η L X H K k : ℝ) (u0 : 0<U) (v0 : 0<V) (ap : 0≤a)
    (bp : 0≤b) (xp : 0<X) (hp : 0≤H) (k0 : 0<K) (kp : 0<k) :
    let r := oddRates U V a b η L X H K
    oddFrequencyRate U V a b η L (k*X) (k*(X+H)) ≤ r.flat + r.inverse*k^(-1/2:ℝ) + r.cusp*k^(1/4:ℝ) := by
  let C := 12*(X+H)/(U^2*V)
  have cp : 0≤C := by dsimp [C]; positivity
  have h := mul_le_mul_of_nonneg_left (poisson_quarter C K k cp k0 kp)
    (by positivity : 0≤b*sqrt a*sqrt U*V)
  have id : 12*(k*(X+H))/(U^2*V) = k*C := by dsimp [C]; ring
  have inv : k^(-1/2:ℝ) = (sqrt k)⁻¹ := by
    rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg kp.le,Real.sqrt_eq_rpow]
  unfold oddFrequencyRate
  rw [id]
  change sqrt (a*η*b)*U*sqrt V + b*sqrt (a*poisson C k)*sqrt U*V +
    sqrt (a*b*L/(2*π))*(U*V)^(3/2:ℝ)/sqrt (k*X) +
    4*(2/π)^(1/4:ℝ)*sqrt a*b*U^(1/4:ℝ)*V^(3/4:ℝ)*(k*(X+H))^(1/4:ℝ) ≤ _
  rw [Real.sqrt_mul ap,Real.sqrt_mul kp.le,Real.mul_rpow kp.le (by positivity : 0≤X+H)]
  dsimp only [oddRates]
  dsimp only [C] at h ⊢
  rw [inv]
  simp only [div_eq_mul_inv,mul_inv_rev] at h ⊢
  linarith only [h]

#print axioms weight_summable
#print axioms inverse_mass
#print axioms poisson_log
#print axioms sqrt_tangent
#print axioms odd_rates
end
end LegendreP2.Proofs.S8SmoothMoments
