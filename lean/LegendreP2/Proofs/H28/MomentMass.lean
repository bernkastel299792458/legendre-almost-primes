import LegendreP2.Proofs.H28.MomentEuler
import LegendreP2.Proofs.H28.MomentEleven
import LegendreP2.Proofs.H28.MomentSupport
import LegendreP2.Proofs.H28.MomentVector

/-! S7, modulus moments in the finite negative band. Assemble the
large-prime convolution for each actual squarefree class. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G15 Finset ModulusMass
noncomputable section

private def remaining (N : ℕ) := (largePrimes N).erase 11

private theorem large {N p : ℕ} (h : p ∈ remaining N) :
    p.Prime ∧ 11 < p ∧ p.Coprime 210 := by
  obtain ⟨neq,inside⟩ := mem_erase.mp h
  obtain ⟨_,prime,away⟩ := mem_filter.mp inside
  refine ⟨prime,?_,prime.coprime_iff_not_dvd.mpr away⟩
  by_contra! le
  have small : ∀ i : Fin 12, i.val.Prime → i.val = 11 ∨ i.val ∣ 210 := by decide
  exact (small ⟨p,by omega⟩ prime).elim neq away

private theorem wpos (d n : ℕ) : 0 ≤ wheel11 d n := by
  have h : 0 ≤ wheelValue 0 d n := by
    unfold wheelValue
    split <;> first | exact weight_pos _ _ | exact le_rfl
  by_cases a : 121 ∣ n
  · have b := (by decide : 11 ∣ 121).trans a
    simp only [wheel11, a,b,ite_true]
    linarith
  · by_cases b : 11 ∣ n <;> simp [wheel11,a,b] <;> linarith

private theorem winvar (d N p m : ℕ) (h : p ∈ remaining N) : wheel11 d (p*m) = wheel11 d m := by
  have pr := large h
  have hc : (11:ℕ).Coprime p := (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
    (fun dv => (pr.2.1.ne ((Nat.prime_dvd_prime_iff_eq (by decide) pr.1).mp dv)))
  have same (q : ℕ) (hq : q.Coprime p) : q ∣ p*m ↔ q ∣ m :=
    ⟨hq.dvd_of_dvd_mul_left,fun hm => hm.trans (dvd_mul_left m p)⟩
  simp only [wheel11,wheel_invar _ _ _ _ pr.2.2, same 11 hc, same 121 (hc.pow_left 2)]

private theorem agree (N d n : ℕ) (hN : 11 ≤ N) (sf : Squarefree n)
    (bound : n ≤ N) (cl : n.gcd 210 = d) :
    classWeight 0 n = wheel11 d n * primeProduct primeExcess (remaining N) n := by
  have mem : 11 ∈ largePrimes N := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hN⟩,by decide,by decide⟩
  have ins : insert 11 (remaining N) = largePrimes N := insert_erase mem
  have sqfree : ¬121 ∣ n := Nat.squarefree_iff_prime_squarefree.mp sf 11 (by decide)
  rw [splitPrimes N n sf bound, cl]
  have erased : 11 ∉ remaining N := by simp [remaining]
  conv_lhs => rw [← ins,primeProduct,prod_insert erased]
  by_cases divides : 11 ∣ n <;>
    simp [wheel11,divides,sqfree,value_eq _ _ sf cl,primeExcess,primeProduct] <;> ring

private theorem dominated (S : Finset ℕ) (N d : ℕ) (hN : 11 ≤ N)
    (hs : ∀ n ∈ S, Squarefree n ∧ n ≤ N) :
    classMass S 0 d ≤ weightedPrefix (wheel11 d) primeExcess (remaining N) N := by
  let C := S.filter (fun n => n.gcd 210 = d)
  have sub : C ⊆ Icc 1 N := by
    intro n hn
    have hi := hs n (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi.1.ne_zero,hi.2⟩
  unfold classMass weightedPrefix
  calc
    _ = ∑ n ∈ C, wheel11 d n * primeProduct primeExcess (remaining N) n := by
      apply sum_congr rfl
      intro n hn
      have hi := hs n (mem_filter.mp hn).1
      exact agree _ _ _ hN hi.1 hi.2 (mem_filter.mp hn).2
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro n _ _
      apply mul_nonneg (wpos ..)
      apply prod_nonneg
      intro p hp
      have h : (1:ℝ) < p := by exact_mod_cast (large hp).1.one_lt
      unfold primeExcess
      have := sub_pos.mpr h
      split <;> positivity

theorem boundClasses (S : Finset ℕ) (N : ℕ) (hN : 11 ≤ N)
    (hs : ∀ n ∈ S, Squarefree n ∧ n ≤ N) : ModulusMass.Bound S N (Real.sqrt N) := by
  intro d hd
  have dv := (Nat.mem_divisors.mp hd).1
  have w := weight_pos 0 d
  have eq : (weightQ 0 d:ℝ) = classWeight 0 d := by unfold weightQ classWeight; push_cast; rfl
  let T := remaining N
  have primes (p : ℕ) (hp : p ∈ T) := (large hp).1
  have xpos (p : ℕ) (hp : p ∈ T) : 0 ≤ primeExcess p := by
    have h : (1:ℝ) < p := by exact_mod_cast (primes p hp).one_lt
    unfold primeExcess; positivity
  have pr (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 11 < p := ⟨primes p hp,(large hp).2.1⟩
  apply (dominated _ _ _ hN hs).trans
  apply (momentTransfer _ _ T _ _ (by positivity) (by positivity) primes xpos
    (fun p hp m => winvar d N p m hp) (fun k => wheel11Base d k dv) N).trans
  have L := eulerLinear T pr
  have R := eulerRoot T pr
  unfold primeExcess
  unfold linear root
  push_cast
  rw [eq]
  calc
    _ ≤ ((122/121:ℝ)*classWeight 0 d*8/(35*d)*(10491/10000))*N +
          ((12/5:ℝ)*classWeight 0 d*53/35*(417/100))*Real.sqrt N := by gcongr
    _ = _ := by ring

theorem signedMassBound (S : Finset ℕ) (closed : divClosed S) (N : ℕ)
    (hN : 11 ≤ N) (support : ∀ n ∈ S, n ≤ N) :
    (gram S)^2 * (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤
      (1396/1000)*(N:ℝ)^2 + 1408*((N:ℝ)*Real.sqrt N) + 257234*N := by
  have h := signedBound S closed (N:ℝ) (Real.sqrt N) (by positivity) (by positivity)
    (boundClasses S N hN (fun n hn => ⟨(closed.2.1 n hn).2,support n hn⟩))
  simpa only [Real.sq_sqrt (Nat.cast_nonneg N)] using h

#print axioms boundClasses
#print axioms signedMassBound

theorem unsignedMassBound (S : Finset ℕ) (closed : divClosed S) (N : ℕ)
    (hN : 11 ≤ N) (support : ∀ n ∈ S, n ≤ N) :
    (∑ u ∈ S, (∑ d ∈ u.divisors, (d:ℝ))/u.totient) ≤ (156/100)*N + 1061*Real.sqrt N := by
  have e := unsignedBound S N (Real.sqrt N) (by positivity) (by positivity)
    (boundClasses S N hN (fun n hn => ⟨(closed.2.1 n hn).2,support n hn⟩))
  exact (sum_congr rfl (fun u hu => sigma_weight u (closed.2.1 u hu).2)).le.trans e

#print axioms unsignedMassBound
end
end LegendreP2.Proofs.H28
