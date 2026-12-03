import LegendreP2.Proofs.H28.MomentClasses
import LegendreP2.Proofs.G15.Wheel

/-! S7 and S8 zeroth lcm moments. Dominate each actual squarefree support
class by its dilated wheel prefix times the large-prime Euler factors. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G15 Finset
noncomputable section

def primeExcess (p : ℕ) : ℝ := 2 / ((p:ℝ)-1)
def largePrimes (N : ℕ) := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ ¬p ∣ 210)

private theorem excess_pos {p : ℕ} (hp : p.Prime) : 0 ≤ primeExcess p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact div_nonneg (by norm_num) (by linarith)

private theorem weight0 (n : ℕ) :
    classWeight 0 n = ∏ p ∈ n.primeFactors, (1 + primeExcess p) := by
  unfold classWeight
  apply prod_congr rfl
  intro p hp
  have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  simp only [Nat.zero_add, pow_one, primeExcess]
  field_simp
  ring

theorem splitPrimes (N n : ℕ) (hn : Squarefree n) (hN : n ≤ N) :
    classWeight 0 n = classWeight 0 (n.gcd 210) * primeProduct primeExcess (largePrimes N) n := by
  have hp210 : (n.gcd 210).primeFactors = n.primeFactors.filter (· ∣ 210) := by
    ext p
    simp only [Nat.mem_primeFactors, Nat.dvd_gcd_iff, Finset.mem_filter]
    have hg : n.gcd 210 ≠ 0 := Nat.gcd_ne_zero_left hn.ne_zero
    have hpos := hn.ne_zero
    tauto
  have hpN : (largePrimes N).filter (· ∣ n) = n.primeFactors.filter (fun p => ¬p ∣ 210) := by
    ext p
    simp only [largePrimes, mem_filter, mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hp,large⟩,dvd⟩
      exact ⟨⟨hp,dvd,hn.ne_zero⟩,large⟩
    · rintro ⟨⟨hp,dvd,_⟩,large⟩
      exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) dvd).trans hN⟩,hp,large⟩,dvd⟩
  have big : primeProduct primeExcess (largePrimes N) n =
      ∏ p ∈ (largePrimes N).filter (· ∣ n), (1+primeExcess p) := by
    simp only [primeProduct, prod_filter]
    apply prod_congr rfl
    intro p _
    split <;> simp_all
  rw [big,hpN,weight0,weight0,hp210,prod_filter_mul_prod_filter_not]

theorem value_eq (n d : ℕ) (hs : Squarefree n) (hd : n.gcd 210 = d) :
    wheelValue 0 d n = classWeight 0 d := by
  have h := Nat.squarefree_iff_prime_squarefree.mp hs
  exact if_pos ⟨hd,h 2 (by decide),h 3 (by decide),h 5 (by decide),h 7 (by decide)⟩

private theorem class_le (S : Finset ℕ) (N d : ℕ)
    (support : ∀ n ∈ S, Squarefree n ∧ n ≤ N) :
    classMass S 0 d ≤ weightedPrefix (wheelValue 0 d) primeExcess (largePrimes N) N := by
  let T := S.filter (fun n => n.gcd 210 = d)
  have sub : T ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hs,_⟩ := mem_filter.mp hn
    have hh := support n hs
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hh.1.ne_zero, hh.2⟩
  unfold classMass weightedPrefix
  calc
    _ = ∑ n ∈ T, wheelValue 0 d n * primeProduct primeExcess (largePrimes N) n := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hS,hd⟩ := mem_filter.mp hn
      have hs := support n hS
      rw [value_eq _ _ hs.1 hd, ← hd, ← splitPrimes _ _ hs.1 hs.2]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro n _ _
      have weight : 0 ≤ wheelValue 0 d n := by
        unfold wheelValue
        split <;> try exact le_rfl
        rw [weight0]
        apply prod_nonneg
        intro p hp
        have := excess_pos (Nat.prime_of_mem_primeFactors hp)
        positivity
      apply mul_nonneg weight
      apply prod_nonneg
      intro p hp
      have := excess_pos (mem_filter.mp hp).2.1
      split <;> positivity

theorem classMassBound (S : Finset ℕ) (N d : ℕ) (hd : d ∣ 210)
    (support : ∀ n ∈ S, Squarefree n ∧ n ≤ N) :
    classMass S 0 d ≤
      ((classWeight 0 d * 8/(35*d)) * ∏ p ∈ largePrimes N, (1+primeExcess p/p))*N +
      ((classWeight 0 d * 53/35) * ∏ p ∈ largePrimes N, (1+primeExcess p/Real.sqrt p))*Real.sqrt N :=
  (class_le _ _ _ support).trans (wheelClassPrefix _ _ _ _ _ hd
    (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ hp => excess_pos (mem_filter.mp hp).2.1)
    (fun _ hp => (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2))

#print axioms classMassBound
end
end LegendreP2.Proofs.H28
