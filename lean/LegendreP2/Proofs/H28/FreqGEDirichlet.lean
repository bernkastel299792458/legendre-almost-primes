import LegendreP2.Proofs.H28.MomentTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! S7 F-SQ, g,e Dirichlet bills. An extra prime transfers a factor
p^(-a), for an arbitrary real a ≥ 1. The resulting Euler product is
dominated by the already certified squared-totient product at a=1. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def coprimePower (a : ℝ) (n : ℕ) : ℝ := if n.Coprime 210 then (n:ℝ)^(-a) else 0

private theorem dirichletInsert (f v : ℕ → ℝ) (z : ℝ) (T : Finset ℕ) (p N : ℕ)
    (prime : p.Prime) (out : p ∉ T) (pr : ∀ q ∈ T, q.Prime)
    (factor : ∀ m, f (p*m) = z*f m) :
    weightedPrefix f v (insert p T) N = weightedPrefix f v T N +
      (v p*z)*weightedPrefix f v T (N/p) := by
  have inv (m : ℕ) : primeProduct v T (p*m) = primeProduct v T m := by
    apply prod_congr rfl
    intro q hq
    have no : ¬q ∣ p := fun h => out (((Nat.prime_dvd_prime_iff_eq (pr q hq) prime).mp h) ▸ hq)
    simp [(pr q hq).dvd_mul,no]
  have expand (n : ℕ) :
      f n*primeProduct v (insert p T) n = f n*primeProduct v T n +
        (if p ∣ n then v p*(f n*primeProduct v T n) else 0) := by
    simp only [primeProduct,prod_insert out]
    split <;> ring
  unfold weightedPrefix
  simp only [expand,sum_add_distrib]
  congr 1
  rw [← sum_filter,sum_on_multiples _ _ _ prime.pos,mul_sum]
  apply sum_congr rfl
  intro m _
  rw [factor,inv]
  ring

theorem dirichletEulerTransfer (a : ℝ) (T : Finset ℕ) (v : ℕ → ℝ)
    (cap : ℝ) (ha : 1 ≤ a) (hc : 0 ≤ cap)
    (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 0 ≤ v p)
    (base : ∀ N : ℕ, (∑ n ∈ Icc 1 N, coprimePower a n) ≤ cap) (N : ℕ) :
    weightedPrefix (coprimePower a) v T N ≤ cap*(∏ p ∈ T, (1+v p/p)) := by
  classical
  induction T using Finset.induction_on generalizing N with
  | empty => simpa [weightedPrefix,primeProduct] using base N
  | @insert p T out ih =>
    have sub : T ⊆ insert p T := subset_insert .. 
    obtain ⟨prime,cop,vp⟩ := pr p (mem_insert_self ..)
    have pp : (1:ℝ) ≤ p := by exact_mod_cast prime.one_le
    have ppos : (0:ℝ) < p := by exact_mod_cast prime.pos
    let E := ∏ q ∈ T, (1+v q/q)
    have epos : 0 ≤ E := prod_nonneg (fun q hq => by have := (pr q (sub hq)).2.2; positivity)
    have step (M : ℕ) := ih (fun q hq => pr q (sub hq)) M
    have fac (m : ℕ) : coprimePower a (p*m) = (p:ℝ)^(-a)*coprimePower a m := by
      by_cases hm : m.Coprime 210
      · have both : (p*m).Coprime 210 := Nat.coprime_mul_iff_left.mpr ⟨cop,hm⟩
        simp only [coprimePower,if_pos both,if_pos hm,Nat.cast_mul,
          Real.mul_rpow ppos.le (Nat.cast_nonneg _)]
      · have no : ¬(p*m).Coprime 210 := fun h => hm (Nat.coprime_mul_iff_left.mp h).2
        simp only [coprimePower,if_neg no,if_neg hm,mul_zero]
    rw [dirichletInsert _ _ _ _ _ _ prime out (fun q hq => (pr q (sub hq)).1) fac,prod_insert out]
    have mono : (p:ℝ)^(-a) ≤ (p:ℝ)⁻¹ := by
      calc
        _ ≤ (p:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le pp (by linarith)
        _ = _ := by rw [Real.rpow_neg ppos.le,Real.rpow_one]
    have amp : v p*(p:ℝ)^(-a) ≤ v p/p :=
      (mul_le_mul_of_nonneg_left mono vp).trans_eq (by ring)
    apply (add_le_add (step N) (mul_le_mul_of_nonneg_left (step (N/p)) (by positivity))).trans
    change cap*E + _*(cap*E) ≤ _
    exact (add_le_add_right (mul_le_mul_of_nonneg_right amp (mul_nonneg hc epos)) _).trans_eq (by ring)

#print axioms dirichletEulerTransfer
end
end LegendreP2.Proofs.H28
