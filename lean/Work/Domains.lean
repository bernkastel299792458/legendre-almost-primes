import Generic
import LegendreP2.Proofs.H25.FutureWheel37Table
namespace LegendreP2.Proofs.H25.WheelTables
open LegendreP2.Skeleton FutureWheel37Sieve FutureWheel37Scaled FutureWheel37Base FutureWheel37Data19 FutureWheel37Table
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
structure PrimeTail where
  cutoff : ℕ
  primes : List ℕ
  prime : ∀ p ∈ primes, p.Prime
  coprime : coprimeAll (modulus 2310 [13,17,19]) primes = true
  positive : 0 < modulus (modulus 2310 [13,17,19]) primes
  factors : ∀ p ∈ (modulus (modulus 2310 [13,17,19]) primes).primeFactors, p ≤ cutoff

def PrimeTail.wheel (P : PrimeTail) : WheelDomain :=
  ⟨modulus (modulus 2310 [13,17,19]) P.primes, P.cutoff, P.positive, P.factors⟩

theorem factors_of_prime_list (ps : List ℕ) (cut : ℕ)
    (hp : ∀ x ∈ ps, x.Prime) (hm : ∀ x ∈ ps, x ≤ cut) :
    ∀ p ∈ ps.prod.primeFactors, p ≤ cut := by
  intro p h
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff pr.prime).mp d
  exact ((Nat.prime_dvd_prime_iff_eq pr (hp x hx)).mp hpx) ▸ hm x hx

def values (P : PrimeTail) (u copies : ℕ) : List ℕ :=
  (pipeline u copies 480 hi2310 lo2310 [13,17,19] hi19 lo19 P.primes).1

theorem checkedCaps (P : PrimeTail) (u copies first : ℕ) (hu : 0 < u) (cs : List (ℕ × ℕ))
    (ok : chk (values P u copies) first cs = true) :
    P.wheel.CapTable (absTableU u first cs) := by
  have sound := @pipeline_sound u copies 480 2310 hi2310 lo2310 [13,17,19] hi19 lo19 P.primes hu
    ub2310 lb2310 (fun s => (congrArg (fun n => wheelCount 2310 s n) len1).le.trans (full2310 s).1)
    (fun s => (full2310 s).2.trans (congrArg (fun n => wheelCount 2310 s n) len2).ge)
    p1 c1 h1 l1 P.prime P.coprime
  have ans := chk_sound_u (u := u) (W := P.wheel.period) (values P u copies) 0 first cs ok sound
  rw [Nat.zero_add] at ans
  exact claims_abs_u cs first ans

def p67 : PrimeTail where
  cutoff := 67
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : modulus (modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ).prod := by decide +kernel
    rw [e]
    exact factors_of_prime_list _ 67 (by decide +kernel) (by decide +kernel)

def p73 : PrimeTail where
  cutoff := 73
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : modulus (modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] : List ℕ).prod := by decide +kernel
    rw [e]
    exact factors_of_prime_list _ 73 (by decide +kernel) (by decide +kernel)

def p97 : PrimeTail where
  cutoff := 97
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : modulus (modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).prod := by decide +kernel
    rw [e]
    exact factors_of_prime_list _ 97 (by decide +kernel) (by decide +kernel)

def p109 : PrimeTail where
  cutoff := 109
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : modulus (modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] : List ℕ).prod := by decide +kernel
    rw [e]
    exact factors_of_prime_list _ 109 (by decide +kernel) (by decide +kernel)

def p113 : PrimeTail where
  cutoff := 113
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : modulus (modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] : List ℕ).prod := by decide +kernel
    rw [e]
    exact factors_of_prime_list _ 113 (by decide +kernel) (by decide +kernel)

end LegendreP2.Proofs.H25.WheelTables
