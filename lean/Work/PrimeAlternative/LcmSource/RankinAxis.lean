import LegendreP2.Proofs.H28.RankinEuler
import LegendreP2.Proofs.H28.LcmRankinMass
import PrimeAlternative.LcmSource.RankinConvolution
import LegendreP2.Proofs.H28.PrimeProductSplit

/-! S7 JOINT_PROOF §V. Preserve the square of each original
Selberg weight when the rank-coloured axis is extended to a positive prefix. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem rankAxisPoint (n N : ℕ) (sq : Squarefree n) (hi : n ≤ N) (t : ℝ) :
    lcmColors n (fun p => (p:ℝ)^(-t))*((n:ℝ)/n.totient)^2 =
    (lcmColors (n.gcd 210) (fun p => (p:ℝ)^(-t))*(((n.gcd 210:ℕ):ℝ)/(n.gcd 210).totient)^2) *
      primeProduct (fun p => 1+rankExcess t p) (largePrimes N) n := by
  have small := sq.squarefree_of_dvd (Nat.gcd_dvd_left n 210)
  rw [totientRatio sq,totientRatio small,← prod_pow,← prod_pow]
  unfold lcmColors
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply (factorSplit _ (Nat.pos_of_ne_zero sq.ne_zero) hi).trans
  congr 2
  funext p; unfold rankExcess; ring

theorem selbergRankinAxis (R C t : ℝ) (r : 1 < R) (m N : ℕ) (J : Finset ℕ)
    (v : ℕ → ℚ) (cap : ℚ) (cp : 0≤cap) (np : 0 < N)
    (v0 : ∀ s ∈ (210:ℕ).divisors, 0 ≤ v s)
    (base : ∀ n : ℕ, classPrefix v n ≤ cap*n)
    (pay : ∀ s ∈ (210:ℕ).divisors, lcmColors s (fun p => (p:ℝ)^(-t))*
      (((s:ℝ)/s.totient)*(coprimePrefix m s:ℝ))^2 ≤ (v s:ℝ))
    (axis : ∀ a ∈ J, a ∈ gramSupport R C ∧ R ≤ (a:ℝ)*m ∧ a ≤ N) :
    (gram (gramSupport R C))^2*(∑ a ∈ J, lcmColors a (fun p => (p:ℝ)^(-t))*
      (selbergCoeff (gramSupport R C) a)^2) ≤
      (cap:ℝ)*N*(∏ p ∈ largePrimes N, (1+rankExcess t p/p))*(1+(8/35)*Real.log N) := by
  let S := gramSupport R C
  let T := largePrimes N
  let h := fun a : ℕ => lcmColors a (fun p => (p:ℝ)^(-t))
  let E := fun a : ℕ => primeProduct (fun p => 1+rankExcess t p) T a
  have eu0 (a : ℕ) : 0 ≤ E a := by
    apply prod_nonneg; intro p hp
    have z := rankExcess_nonneg (t:=t) (mem_filter.mp hp).2.1
    split <;> linarith
  have each (a : ℕ) (ha : a ∈ J) : (gram S)^2*(h a*(selbergCoeff S a)^2) ≤ wheelMix v a*E a := by
    obtain ⟨hs,box,hi⟩ := axis a ha
    have sf := (mem_filter.mp hs).2.2.1
    let s := a.gcd 210
    let F := (coprimePrefix m s:ℝ)
    have b := coefficientPrefix r a s m (Nat.gcd_dvd_left ..) hs box
    have g0 : 0 ≤ gram S := sum_nonneg (fun _ _ => by positivity)
    have b2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) g0) b 2
    simp only [mul_pow,sq_abs] at b2
    have h0 : 0 ≤ h a := prod_nonneg (fun _ _ => add_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
    have weight := rankAxisPoint a N sf hi t
    rw [wheelMix_value v a sf]
    calc
      _ = h a*((selbergCoeff S a)^2*(gram S)^2) := by ring
      _ ≤ h a*(((a:ℝ)/a.totient)^2*F^2) := mul_le_mul_of_nonneg_left b2 h0
      _ = (h s*(((s:ℝ)/s.totient)*F)^2)*E a := by
        rw [← mul_assoc,weight]; dsimp only [s,h,E,T,F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pay s (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩)) (eu0 _)
  rw [mul_sum]
  apply (sum_le_sum each).trans
  apply le_trans _ (rankinConvolution v cap cp base (rankExcess t) T (fun p hp =>
    ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2,
      rankExcess_nonneg (mem_filter.mp hp).2.1⟩) N np)
  apply sum_le_sum_of_subset_of_nonneg (fun a ha => mem_Icc.mpr
    ⟨(mem_filter.mp (axis a ha).1).2.1,(axis a ha).2.2⟩)
  intro a _ _
  apply mul_nonneg _ (eu0 a)
  apply sum_nonneg
  intro d hd
  have w0 : 0 ≤ G15.wheelValue 0 d a := by unfold G15.wheelValue; split <;> simp [weight_pos]
  exact mul_nonneg (div_nonneg (by exact_mod_cast v0 d hd) (weight_pos 0 d)) w0

#print axioms rankAxisPoint
#print axioms selbergRankinAxis

theorem unitRankinAxis (R C t : ℝ) (N : ℕ) (J : Finset ℕ)
    (v : ℕ → ℚ) (cap : ℚ) (cp : 0 ≤ cap) (np : 0 < N)
    (v0 : ∀ s ∈ (210:ℕ).divisors, 0 ≤ v s)
    (base : ∀ n : ℕ, classPrefix v n ≤ cap*n)
    (pay : ∀ s ∈ (210:ℕ).divisors, lcmColors s (fun p => (p:ℝ)^(-t)) ≤ (v s:ℝ))
    (axis : ∀ a ∈ J, a ∈ gramSupport R C ∧ a ≤ N)
    (unit : ∀ a ∈ J, |selbergCoeff (gramSupport R C) a| ≤ 1) :
    (∑ a ∈ J, lcmColors a (fun p => (p:ℝ)^(-t))*(selbergCoeff (gramSupport R C) a)^2) ≤
      (cap:ℝ)*N*(∏ p ∈ largePrimes N, (1+rankExcess t p/p))*(1+(8/35)*Real.log N) := by
  let S := gramSupport R C
  let T := largePrimes N
  let h := fun a : ℕ => lcmColors a (fun p => (p:ℝ)^(-t))
  let E := fun a : ℕ => primeProduct (fun p => 1+rankExcess t p) T a
  have pos (n : ℕ) : 0 ≤ h n := prod_nonneg fun p _ =>
    add_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) (-t))
  have eu0 (n : ℕ) : 0 ≤ E n := by
    apply prod_nonneg; intro p hp
    have z := rankExcess_nonneg (t:=t) (mem_filter.mp hp).2.1
    split <;> linarith
  have each (a : ℕ) (ha : a ∈ J) : h a*(selbergCoeff S a)^2 ≤ wheelMix v a*E a := by
    obtain ⟨hs,hi⟩ := axis a ha
    have sf := (mem_filter.mp hs).2.2.1
    have x := pow_le_pow_left₀ (abs_nonneg _) (unit a ha) 2
    simp only [sq_abs,one_pow] at x
    have split := factorSplit (fun p : ℕ => 2+(p:ℝ)^(-t)) (Nat.pos_of_ne_zero sf.ne_zero) hi
    have cmp : primeProduct (fun p : ℕ => 2+(p:ℝ)^(-t)-1) T a ≤ E a := by
      apply prod_le_prod₀
      · intro p hp
        have nn := Real.rpow_nonneg (Nat.cast_nonneg p) (-t)
        split <;> linarith
      · intro p hp
        have p1 : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.one_lt
        have H : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
        have H2 := one_le_pow₀ H (n:=2)
        have z0 := Real.rpow_nonneg (Nat.cast_nonneg p) (-t)
        simp only [rankExcess]
        split <;> simp_all only [if_true,if_false] <;>
          nlinarith only [H2,mul_nonneg z0 (sub_nonneg.mpr H2)]
    have sd : a.gcd 210 ∈ (210:ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
    rw [wheelMix_value v a sf]
    calc
      _ ≤ h a := by simpa only [mul_one] using mul_le_mul_of_nonneg_left x (pos a)
      _ = h (a.gcd 210)*primeProduct (fun p : ℕ => 2+(p:ℝ)^(-t)-1) T a := split
      _ ≤ _ := (mul_le_mul_of_nonneg_left cmp (pos _)).trans (mul_le_mul_of_nonneg_right (pay _ sd) (eu0 a))
  apply (sum_le_sum each).trans
  apply le_trans _ (rankinConvolution v cap cp base (rankExcess t) T (fun p hp =>
    ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2,
      rankExcess_nonneg (mem_filter.mp hp).2.1⟩) N np)
  apply sum_le_sum_of_subset_of_nonneg (fun a ha => mem_Icc.mpr
    ⟨(mem_filter.mp (axis a ha).1).2.1,(axis a ha).2⟩)
  intro a _ _
  apply mul_nonneg _ (eu0 a)
  apply sum_nonneg; intro d hd
  have w0 : 0 ≤ G15.wheelValue 0 d a := by unfold G15.wheelValue; split <;> simp [weight_pos]
  exact mul_nonneg (div_nonneg (by exact_mod_cast v0 d hd) (weight_pos 0 d)) w0

#print axioms unitRankinAxis
end
end LegendreP2.Proofs.H28
