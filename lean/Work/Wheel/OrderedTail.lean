import Domains

namespace LegendreP2.Proofs.H25.WheelTables.OrderedTail
open FutureWheel37Sieve
set_option maxHeartbeats 0

theorem insertFactors {p W cap : ℕ} (pp : p.Prime) (hp : p ≤ cap) (pos : 0 < W)
    (old : ∀ q ∈ W.primeFactors,q ≤ cap) : ∀ q ∈ (p*W).primeFactors,q ≤ cap := by
  intro q hq
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
  rcases prime.dvd_mul.mp dvd with left | right
  · exact ((Nat.prime_dvd_prime_iff_eq prime pp).mp left).le.trans hp
  · exact old q (Nat.mem_primeFactors.mpr ⟨prime,right,pos.ne'⟩)

theorem coprime {ps : List ℕ} {W cutoff : ℕ} (pos : 0 < W)
    (past : ∀ q∈W.primeFactors,q ≤ cutoff) (primes : ∀ q∈ps,q.Prime)
    (sorted : ps.Pairwise (· < ·)) (above : ∀ q ∈ ps, cutoff < q) : coprimeAll W ps=true := by
  induction ps generalizing W cutoff with
  | nil => rfl
  | cons p tail ih =>
    have pp := primes p (List.mem_cons_self ..)
    have large := above p (List.mem_cons_self ..)
    have free : ¬ p ∣ W := fun dvd => (Nat.not_le_of_lt large)
      (past p (Nat.mem_primeFactors.mpr ⟨pp,dvd,pos.ne'⟩))
    obtain ⟨next,order⟩ := List.pairwise_cons.mp sorted
    have rest := ih (W:=p*W) (cutoff:=p) (Nat.mul_pos pp.pos pos)
      (insertFactors pp le_rfl pos (fun q hq=>(past q hq).trans large.le))
      (fun q hq=>primes q (List.mem_cons_of_mem p hq)) order next
    simp only [coprimeAll,(pp.coprime_iff_not_dvd.mpr free).gcd_eq_one,rest]
    rfl

theorem bounded {ps : List ℕ} {W cap : ℕ} (pos : 0 < W)
    (old : ∀ q∈W.primeFactors,q ≤ cap) (primes : ∀ q∈ps,q.Prime) (limit : ∀ q∈ps,q≤cap) :
    0 < modulus W ps ∧ ∀ q∈(modulus W ps).primeFactors,q≤cap := by
  induction ps generalizing W with
  | nil => exact ⟨pos,old⟩
  | cons p tail ih =>
    have pp := primes p (List.mem_cons_self ..)
    exact ih (Nat.mul_pos pp.pos pos) (insertFactors pp (limit p (List.mem_cons_self ..)) pos old)
      (fun q h=>primes q (List.mem_cons_of_mem p h)) (fun q h=>limit q (List.mem_cons_of_mem p h))

def build (ps : List ℕ) (cap : ℕ) (hcap : 19 ≤ cap) (primes : ∀ q∈ps,q.Prime)
    (sorted : ps.Pairwise (· < ·)) (above : ∀ q∈ps,19<q) (limit : ∀ q∈ps,q≤cap) : PrimeTail := by
  let W := modulus 2310 [13,17,19]
  have wp : 0 < W := by decide
  have factor : ∀ q∈W.primeFactors, q≤19 := by
    change ∀ q ∈ ([2,3,5,7,11,13,17,19] : List ℕ).prod.primeFactors,q≤19
    apply factors_of_prime_list <;> decide
  have h := bounded (W:=W) wp (fun q hq =>(factor q hq).trans hcap) primes limit
  exact ⟨cap,ps,primes,coprime wp factor primes sorted above,h.1,h.2⟩

#print axioms build
end LegendreP2.Proofs.H25.WheelTables.OrderedTail
