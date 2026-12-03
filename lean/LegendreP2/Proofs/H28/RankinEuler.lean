import LegendreP2.Proofs.H28.PrimeEnvelope
import LegendreP2.Proofs.G15.Euler

/-! S7 JOINT_PROOF §V. Rankin Euler factor beyond the tabulated head. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section
def rankExcess (t : ℝ) (p : ℕ) := (2+(p:ℝ)^(-t))*primeRatio p^2-2

theorem rankExcess_nonneg {t : ℝ} {p : ℕ} (prime : p.Prime) : 0 ≤ rankExcess t p := by
  have pr : (1:ℝ)<p := by exact_mod_cast prime.one_lt
  have H : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
  have H2 := one_le_pow₀ H (n:=2)
  have h := Real.rpow_nonneg (Nat.cast_nonneg p) (-t)
  unfold rankExcess
  nlinarith only [H2,mul_nonneg h (sq_nonneg (primeRatio p))]

private theorem localRankin (p : ℕ) (pr : p.Prime) (t : ℝ) (tp : 0<t) :
    1+rankExcess t p/p ≤
      (1+2/(((p:ℝ)-1)*(p:ℝ)^t))*(1+2/((p:ℝ)*(p-1)))^5 := by
  let x := (p:ℝ)
  let z := x^(-t)
  let G := 2/(x*(x-1))
  let F := 2/((x-1)*x^t)
  have p2 : (2:ℝ) ≤ x := by dsimp only [x]; exact_mod_cast pr.two_le
  have px : 0 < x := by linarith
  have px1 : 0 < x-1 := by linarith
  have powp := Real.rpow_pos_of_pos px t
  have zp : 0 ≤ z := Real.rpow_nonneg px.le _
  have z1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have ratio : primeRatio p^2-1 ≤ 3/(x-1) := by
    change (x/(x-1))^2-1 ≤ _
    field_simp
    nlinarith
  have v : rankExcess t p ≤ z+9/(x-1) := by
    have h := mul_le_mul_of_nonneg_left ratio (show 0≤2+z by linarith)
    have j := mul_le_mul_of_nonneg_right (show 2+z≤3 by linarith) (show 0≤3/(x-1) by positivity)
    change (2+z)*primeRatio p^2-2 ≤ _
    calc
      _ = z+(2+z)*(primeRatio p^2-1) := by ring
      _ ≤ z+3*(3/(x-1)) := add_le_add le_rfl (h.trans j)
      _ = _ := by ring
  have term : z/x ≤ F := by
    dsimp only [F,z]
    rw [Real.rpow_neg px.le,inv_eq_one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg powp.le (by linarith : 0≤x+1)]
  have f0 : 0 ≤ F := by dsimp [F]; positivity
  have g0 : 0 ≤ G := by dsimp [G]; positivity
  have g : 9/(x-1)/x ≤ 5*G := by
    dsimp [G]; field_simp; norm_num
  have lb := one_add_mul_le_pow (show -2 ≤ G by linarith) 5
  change 1+rankExcess t p/x ≤ (1+F)*(1+G)^5
  apply le_trans _ (mul_le_mul_of_nonneg_left lb (by linarith))
  have h := div_le_div_of_nonneg_right v px.le
  rw [add_div] at h
  push_cast
  nlinarith only [h,g,term,mul_nonneg f0 g0]

def rankTailExponent (t : ℝ) :=
  (2*(1+1/840:ℝ))*((48/210)*(630:ℝ)^(-t)/t)+10/997

theorem rankTail (T : Finset ℕ) (t : ℝ) (tp : 0<t)
    (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 997<p) :
    (∏ p ∈ T, (1+rankExcess t p/p)) ≤ Real.exp (rankTailExponent t) := by
  have a := G15.zeroth_moment_euler_wheel T 3 t (by decide) tp (fun p hp => by
    have := (pr p hp).2.2; omega) (fun p hp => (pr p hp).2.1.symm)
  have b := G15.zeroth_moment_euler_one T 997 (by decide) (fun p hp => (pr p hp).2.2)
  apply (prod_le_prod₀ (fun p hp => by have := rankExcess_nonneg (t:=t) (pr p hp).1; positivity)
    (fun p hp => localRankin p (pr p hp).1 t tp)).trans
  rw [prod_mul_distrib,prod_pow,rankTailExponent,Real.exp_add]
  have pos : 0 ≤ ∏ p ∈ T, (1+2/((p:ℝ)*(p-1))) := by
    apply prod_nonneg; intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (pr p hp).1.one_lt
    have := sub_pos.mpr h; positivity
  apply mul_le_mul _ _ (pow_nonneg pos 5) (Real.exp_pos _).le
  · norm_num at a ⊢; convert a using 1 <;> ring
  · apply (pow_le_pow_left₀ pos b 5).trans_eq
    rw [← Real.exp_nat_mul]; norm_num

theorem reciprocalPowerCap (p d : ℕ) (dp : 0<d) (pp : 0<p) (z : ℚ)
    (zp : 0≤z) (test : 1 ≤ p*z^d) : (p:ℝ)^(-(1/(d:ℝ))) ≤ z := by
  have zd : (0:ℝ)≤z := by exact_mod_cast zp
  have pd : (0:ℝ)<p := by exact_mod_cast pp
  have dd : (0:ℝ)<d := by exact_mod_cast dp
  have zpow : (1:ℝ) ≤ p*(z:ℝ)^d := by exact_mod_cast test
  have root : ((p:ℝ)^(1/(d:ℝ)))^d = p := by
    rw [← Real.rpow_mul_natCast pd.le,one_div_mul_cancel dd.ne',Real.rpow_one]
  rw [Real.rpow_neg pd.le,inv_eq_one_div,div_le_iff₀ (Real.rpow_pos_of_pos pd _)]
  apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg zd (Real.rpow_nonneg pd.le _)) dp.ne').mp
  rw [one_pow,mul_pow,root,mul_comm]
  exact zpow

#print axioms rankTail
#print axioms reciprocalPowerCap
end
end LegendreP2.Proofs.H28

