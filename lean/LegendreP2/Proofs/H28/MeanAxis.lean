import LegendreP2.Proofs.H28.MeanWheel
import LegendreP2.Proofs.H28.PrimeEnvelope

/-! S7 JOINT_PROOF §IV. Bound the actual squares of the restricted
Selberg coefficients in a dyadic support, before extending the positive
majorant to the whole integer prefix. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def totientExcess (p : ℕ) : ℝ := primeRatio p^2-1

private theorem ratioOne {p : ℕ} (pr : p.Prime) : 1 ≤ primeRatio p := by
  have gt : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  unfold primeRatio
  rw [one_le_div (by linarith)]
  linarith

private theorem excessNonneg {p : ℕ} (pr : p.Prime) : 0 ≤ totientExcess p := by
  have h := ratioOne pr
  unfold totientExcess
  nlinarith only [h,sq_nonneg (primeRatio p-1)]

theorem splitTotient (u N : ℕ) (sq : Squarefree u) (ub : u ≤ N) :
    ((u:ℝ)/u.totient)^2 = (((u.gcd 210:ℕ):ℝ)/(u.gcd 210).totient)^2 *
      primeProduct totientExcess (largePrimes N) u := by
  have squareSmall := sq.squarefree_of_dvd (Nat.gcd_dvd_left u 210)
  have head : (u.gcd 210).primeFactors = u.primeFactors.filter (· ∣ 210) := by
    ext p
    simp only [Nat.mem_primeFactors,Nat.dvd_gcd_iff,mem_filter]
    have hg : u.gcd 210 ≠ 0 := Nat.gcd_ne_zero_left sq.ne_zero
    have := sq.ne_zero
    tauto
  have tail : (largePrimes N).filter (· ∣ u) = u.primeFactors.filter (fun p => ¬p ∣ 210) := by
    ext p
    simp only [largePrimes,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,pr,big⟩,dvd⟩
      exact ⟨⟨pr,dvd,sq.ne_zero⟩,big⟩
    · rintro ⟨⟨pr,dvd,_⟩,big⟩
      exact ⟨⟨⟨pr.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) dvd).trans ub⟩,pr,big⟩,dvd⟩
  rw [totientRatio sq,totientRatio squareSmall,← prod_pow,← prod_pow,head]
  have tailProduct : primeProduct totientExcess (largePrimes N) u =
      ∏ p ∈ (largePrimes N).filter (· ∣ u), primeRatio p^2 := by
    simp only [primeProduct,prod_filter]
    apply prod_congr rfl
    intro p _
    split <;> simp_all [totientExcess]
  rw [tailProduct,tail,prod_filter_mul_prod_filter_not]

theorem selbergMeanAxis (R C : ℝ) (hR : 1 < R) (k m N : ℕ) (J : Finset ℕ)
    (v : ℕ → ℚ) (cap : ℚ) (cap0 : 0 ≤ cap)
    (v0 : ∀ s ∈ (210:ℕ).divisors, 0 ≤ v s)
    (base : ∀ n : ℕ, classPrefix v n ≤ cap*n)
    (pay : ∀ s ∈ (210:ℕ).divisors, s.Coprime (k.gcd 210) →
      (((s:ℚ)/s.totient)*coprimePrefix m ((k.gcd 210)*s))^2 ≤ v s)
    (axis : ∀ u ∈ J, k*u ∈ gramSupport R C ∧ R ≤ ((k*u:ℕ):ℝ)*m ∧ u ≤ N) :
    (gram (gramSupport R C))^2*(∑ u ∈ J, (selbergCoeff (gramSupport R C) (k*u))^2) ≤
      ((k:ℝ)/k.totient)^2*((cap:ℝ)*∏ p ∈ largePrimes N, (1+totientExcess p/p))*N := by
  let T := largePrimes N
  let S := gramSupport R C
  let H := fun b : ℕ => (b:ℝ)/b.totient
  have mix0 (n : ℕ) : 0 ≤ wheelMix v n := by
    apply sum_nonneg
    intro d hd
    have w0 : 0 ≤ G15.wheelValue 0 d n := by unfold G15.wheelValue; split <;> simp [weight_pos]
    exact mul_nonneg (div_nonneg (by exact_mod_cast v0 d hd) (weight_pos 0 d)) w0
  have loc (u : ℕ) (hu : u ∈ J) :
      (gram S)^2*(selbergCoeff S (k*u))^2 ≤ H k^2 *
      (wheelMix v u * primeProduct totientExcess T u) := by
    obtain ⟨hs,hbound,un⟩ := axis u hu
    have sf := (mem_filter.mp hs).2.2.1
    have cop := Nat.coprime_of_squarefree_mul sf
    have us := sf.squarefree_of_dvd (dvd_mul_left u k)
    let t := k.gcd 210
    let s := u.gcd 210
    have su : s ∣ u := Nat.gcd_dvd_left .. 
    have tk : t ∣ k := Nat.gcd_dvd_left ..
    have sc : s.Coprime t := (Nat.Coprime.of_dvd_left su (Nat.Coprime.of_dvd_right tk cop.symm))
    have vBound : (H s*(coprimePrefix m (t*s):ℝ))^2 ≤ (v s:ℝ) := by
      simpa only [H,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using
        (Rat.cast_le (K:=ℝ)).mpr (pay s (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩) sc)
    have weight := coefficientPrefix hR (k*u) (t*s) m (Nat.mul_dvd_mul tk su) hs hbound
    rw [Nat.totient_mul cop,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm] at weight
    have gn : 0 ≤ gram S := sum_nonneg (fun _ _ => by positivity)
    have sqW := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) gn) weight 2
    have p0 : 0 ≤ primeProduct totientExcess T u := by
      apply prod_nonneg
      intro p hp
      have h := excessNonneg (mem_filter.mp hp).2.1
      split <;> linarith
    rw [wheelMix_value v u us]
    have hsplit := splitTotient u N us un
    change H u^2 = H s^2*primeProduct totientExcess T u at hsplit
    simp only [mul_pow,sq_abs] at sqW
    calc
      _ = (selbergCoeff S (k*u))^2*(gram S)^2 := by ring
      _ ≤ H k^2*H u^2*(coprimePrefix m (t*s):ℝ)^2 := sqW
      _ = H k^2*((H s*(coprimePrefix m (t*s):ℝ))^2*primeProduct totientExcess T u) := by
        rw [hsplit]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vBound p0) (sq_nonneg _)
  have inc : J ⊆ Icc 1 N := by
    intro u hu
    have pos := (mem_filter.mp (axis u hu).1).2.1
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left pos,(axis u hu).2.2⟩
  rw [mul_sum]
  apply (sum_le_sum loc).trans
  rw [← mul_sum]
  have extended : (∑ u ∈ J, wheelMix v u * primeProduct totientExcess T u) ≤
      weightedPrefix (wheelMix v) totientExcess T N := by
    apply sum_le_sum_of_subset_of_nonneg inc
    intro n _ _
    apply mul_nonneg (mix0 n)
    apply prod_nonneg
    intro p hp
    have h := excessNonneg (mem_filter.mp hp).2.1
    split <;> linarith
  have h := wheelMixTransfer v cap totientExcess T cap0 base (fun p hp =>
    ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2,
      excessNonneg (mem_filter.mp hp).2.1⟩) N
  exact (mul_le_mul_of_nonneg_left (extended.trans h) (sq_nonneg _)).trans_eq (by ring)

#print axioms splitTotient
#print axioms selbergMeanAxis
end
end LegendreP2.Proofs.H28
