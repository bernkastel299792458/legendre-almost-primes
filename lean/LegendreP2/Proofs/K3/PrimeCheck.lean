import LegendreP2.Proofs.K3.Walk
import LegendreP2.Interval.Exp

/-! K3.  Small kernel checkers used by the generated Gram tables, with their soundness proofs:
trial division by a sorted list of primes up to 1000 (`tdl`, exact below 1001²), a primality check
for whole lists (`allPrime`), a strict-order check (`sortedFrom`), the chain-splitting step for
`walk`, and the assembly lemma `entry_of` turning a checked walk value into `log R + b ≤ G(R)`. -/

noncomputable section
open Finset LegendreP2.Skeleton LegendreP2.Interval
namespace LegendreP2.Proofs.K3.PrimeCheck
open LegendreP2.Proofs.K3

set_option maxRecDepth 100000

/-- Kernel-cheap primality test, exact below 1024 (trial division by 2..31). -/
def isP (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range' 2 30).all (fun d => Nat.blt n (d*d) || Nat.blt 0 (n % d))

theorem isP_iff (n : ℕ) (hn : n < 1024) : isP n = true ↔ n.Prime := by
  unfold isP
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true,
    Nat.ble_eq, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hn0 : 0 < n := by omega
    have hm := Nat.minFac_sq_le_self hn0 hp
    have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hm2 := hmp.two_le
    rw [sq] at hm
    have hlt : n.minFac < 32 := by
      by_contra hc
      have : 32 * 32 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hz := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac ⟨hm2, by omega⟩ with h1 | h1 <;> omega
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdd : n < d * d
    · exact Or.inl hdd
    · right
      by_contra h0
      have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd d hdv with h | h
      · omega
      · subst h; nlinarith

/-- The primes up to 1000. -/
def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
  773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907,
  911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- Strict increase check (tail-recursive in the kernel). -/
def sortedFrom (a : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => cond (Nat.blt a p) (ih p) false) L a

theorem sortedFrom_spec : ∀ (a : ℕ) (L : List ℕ), sortedFrom a L = true →
    (∀ x ∈ L, a < x) ∧ L.Pairwise (· < ·)
  | _, [], _ => ⟨by simp, List.Pairwise.nil⟩
  | a, p :: L, h => by
    have h' : cond (Nat.blt a p) (sortedFrom p L) false = true := h
    cases hb : Nat.blt a p
    · rw [hb] at h'; exact absurd h' (by simp)
    · rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := sortedFrom_spec p L h'
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hap
      · exact hap.trans (h1 x hx)

/-- Trial division by a sorted list, stopping at the first `p` with `n < p²`. -/
def tdl (n : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ ih => cond (Nat.blt n (p*p)) true (cond (Nat.blt 0 (n % p)) ih false)) L

theorem tdl_spec (n : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → tdl n L = true →
    ∀ q ∈ L, q * q ≤ n → 0 < n % q
  | [], _, _ => by simp
  | p :: L, hL, h => by
    have h' : cond (Nat.blt n (p*p)) true (cond (Nat.blt 0 (n % p)) (tdl n L) false) = true := h
    have hL' := List.pairwise_cons.mp hL
    intro q hq hqq
    cases hb : Nat.blt n (p*p)
    · rw [hb] at h'
      cases hc : Nat.blt 0 (n % p)
      · rw [hc] at h'; exact absurd h' (by simp)
      · rw [hc] at h'
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.blt_eq.mp hc
        · exact tdl_spec n L hL'.2 h' q hq hqq
    · have hn := Nat.blt_eq.mp hb
      exfalso
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := hL'.1 q hq
        have : p * p ≤ q * q := Nat.mul_le_mul this.le this.le
        omega

theorem small_sorted : small.Pairwise (· < ·) := (sortedFrom_spec 0 small (by decide +kernel)).2

private theorem small_check :
    (List.range 1001).all (fun q => !(isP q) || small.contains q) = true := by decide +kernel

theorem small_complete (q : ℕ) (hq : q.Prime) (h : q ≤ 1000) : q ∈ small := by
  have := List.all_eq_true.mp small_check q (List.mem_range.mpr (by omega))
  rw [(isP_iff q (by omega)).mpr hq] at this
  simpa using this

theorem prime_of_tdl (n : ℕ) (h2 : 2 ≤ n) (hn : n < 1002001) (h : tdl n small = true) :
    n.Prime := by
  by_contra hp
  have hn0 : 0 < n := by omega
  have hm := Nat.minFac_sq_le_self hn0 hp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  rw [sq] at hm
  have hle : n.minFac ≤ 1000 := by
    by_contra hc
    have : 1001 * 1001 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have := tdl_spec n small small_sorted h n.minFac (small_complete _ hmp hle) hm
  have hz := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  omega

/-- Primality of every element (tail-recursive in the kernel). -/
def allPrime (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ ih => cond (Nat.ble 2 p && Nat.blt p 1002001 && tdl p small) ih false) L

theorem allPrime_spec : ∀ L : List ℕ, allPrime L = true → ∀ p ∈ L, p.Prime
  | [], _ => by simp
  | p :: L, h => by
    have h' : cond (Nat.ble 2 p && Nat.blt p 1002001 && tdl p small) (allPrime L) false = true := h
    cases hb : (Nat.ble 2 p && Nat.blt p 1002001 && tdl p small)
    · rw [hb] at h'; exact absurd h' (by simp)
    · rw [hb] at h'
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact prime_of_tdl q hb.1.1 hb.1.2 hb.2
      · exact allPrime_spec L h' q hq

theorem prime_split (L : List ℕ) (n : ℕ) (h1 : ∀ p ∈ L.take n, p.Prime)
    (h2 : ∀ p ∈ L.drop n, p.Prime) : ∀ p ∈ L, p.Prime := by
  intro p hp
  rw [← List.take_append_drop n L, List.mem_append] at hp
  rcases hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

/-- One splitting step of the depth-first sum, with all numbers explicit. -/
theorem walk_step2 (R S : ℕ) (P : List ℕ) (i j d f p d' f' : ℕ) (hp : P.getD i 0 = p)
    (hj : i + 1 = j) (hpos : 0 < p) (hlt : d * p < R) (hd : d * p = d') (hf : f * (p - 1) = f') :
    walk R S (P.drop i) d f = walk R S (P.drop j) d f + walk R S (P.drop j) d' f' := by
  subst hj hd hf
  have hi : i < P.length := by
    by_contra h
    rw [List.getD_eq_default _ _ (by omega)] at hp
    omega
  rw [List.getD_eq_getElem _ _ hi] at hp
  rw [List.drop_eq_getElem_cons hi, hp, walk_cons_lt R S p _ d f hlt]

/-- A checked walk value and a certified upper bound `l ≥ log R` give a table entry. -/
theorem entry_of (R S W : ℕ) (l b : ℚ) (P : List ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hL : P.Pairwise (· < ·)) (hR : 1 < R) (hS : 0 < S) (hW : W ≤ walk R S (P.drop 0) 1 1)
    (hl : (R : ℚ) ≤ (expPoint 16 l).lo) (hb : b = (W : ℚ) / S - l) :
    Real.log (R : ℕ) + (b : ℝ) ≤ gram (gramSupport ((R : ℕ) : ℝ) (R : ℕ)) := by
  have g := walk_floor_nat R S W P hp hL hR hS (by simpa using hW)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have e := ((Rat.cast_le (K := ℝ)).mpr hl).trans (expPoint_sound 16 l).1
  push_cast at e
  have hlog : Real.log R ≤ (l : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log hR0 e
  subst hb
  push_cast at g ⊢
  linarith

end LegendreP2.Proofs.K3.PrimeCheck
