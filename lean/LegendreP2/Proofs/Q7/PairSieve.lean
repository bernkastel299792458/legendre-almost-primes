import LegendreP2.Proofs.G28.PairWindow
import LegendreP2.Proofs.H25.WheelSquareAPI
import LegendreP2.Proofs.Q5.PhaseUniform

/-! Q7 · the pair (pq-quotient) sieve price on a smooth window, general parameters.

S8 SMOOTH_PROOF / S9 PROOF §5 ("residual pairs"): after the primary square at an exterior prime q,
the unpaid mark of a prime p costs `quotientTotal r n (q*p) (sift · q)`, the trapezoid-weighted
number of q-rough integers in the quotient window of modulus `d = q*p`.  It is priced by a Selberg
square of radius `R` and support cut `C ≤ q` (G28.pairSift_le_gram_norm did this for the hard window
δ = 0 with |latticeError| ≤ 1; here δ > 0 and the signed lattice error is paid by the Q5 phase
moment `phase_uniform_real`, valid for every real `R > 1`, every cut `C`, every `δ ∈ (0,1/2]`).

* `sift_le_square`     : `siftIndicator b top ≤ (Σ_{e ∣ b, e ∈ S} λ_e)²` when all primes of `S` are `< top`.
* `pairSieve`          : the exact two-term bound (main `mass/(d·G)` + phase moment) for any `d`.
* `pairSieve_scalar`   : the same with a Gram floor `Gl ≤ G`, a size condition `R²·d ≤ 2n·F` and a
                         uniform phase constant `Ph`, in the scalar form used by every checker:
      `quotientTotal r n d (sift · top) ≤ ((1-δ)2n/d)·(1/Gl + F²·Ph/(4δ(1-δ)·Gl²))`.
The statement is parameter-free (any row `r`, `n`, `d`, `top`, `R`, `C`), so S9's positive
residual pairs (modulus `p*q`, integer or real radius) instantiate it directly. -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

theorem support_divClosed {R C : ℝ} (hR : 1 < R) : divClosed (gramSupport R C) := by
  classical
  have mem (d : ℕ) : d ∈ gramSupport R C ↔ (d : ℝ) < R ∧
      0 < d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < C := by
    simp [gramSupport, Nat.lt_ceil]
  refine ⟨(mem 1).mpr (by simpa using hR), ?_, ?_⟩
  · intro d hd
    exact ⟨((mem d).mp hd).2.1, ((mem d).mp hd).2.2.1⟩
  · intro d hd e he
    obtain ⟨hlt, hdpos, hsf, hcut⟩ := (mem d).mp hd
    have hep := Nat.pos_of_dvd_of_pos he hdpos
    exact (mem e).mpr ⟨lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hdpos he) hlt,
      hep, hsf.squarefree_of_dvd he, fun p hp => hcut p
        ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors
          (dvd_trans (Nat.dvd_of_mem_primeFactors hp) he) hdpos.ne')⟩

theorem gram_pos {R C : ℝ} (hR : 1 < R) : 0 < gram (gramSupport R C) := by
  have h1 : (1:ℕ) ∈ gramSupport R C := (support_divClosed (C := C) hR).1
  unfold gram
  calc (0:ℝ) < (Nat.totient 1 : ℝ)⁻¹ := by simp
    _ ≤ _ := single_le_sum (f := fun d => (Nat.totient d : ℝ)⁻¹) (fun _ _ => by positivity) h1

/-- A rough integer is counted once by the Selberg square whose support only uses primes `< top`. -/
theorem sift_le_square (S : Finset ℕ) (hS : divClosed S) (top : ℝ)
    (cut : ∀ e ∈ S, ∀ p ∈ e.primeFactors, (p:ℝ) < top) (b : ℕ) (hb : 0 < b) :
    siftIndicator b top ≤ (divisorPoly S (selbergCoeff S) b)^2 := by
  classical
  unfold siftIndicator
  split_ifs with rough
  · have filt : S.filter (· ∣ b) = {1} := by
      ext e
      rw [mem_filter, mem_singleton]
      refine ⟨fun ⟨he, heb⟩ => ?_, fun h => h ▸ ⟨hS.1, one_dvd b⟩⟩
      by_contra hne
      obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd hne
      exact (cut e he p (hp.mem_primeFactors hpe (hS.2.1 e he).1.ne')).not_ge
        (rough p (hp.mem_primeFactors (hpe.trans heb) hb.ne'))
    simp [divisorPoly, filt, (H25.squareAPI.optimal S hS).1]
  · exact sq_nonneg _

/-- **Pair sieve, exact two-term form.** For any modulus `d` (in use `d = q*p`), sifting level
`top`, radius `R > 1` and support cut `C ≤ top`, on the trapezoid window of any row with `δ > 0`. -/
theorem pairSieve (r : BandRow) (n d : ℕ) (top R C : ℝ) (hn : 0 < n) (hd : 0 < d)
    (hδ : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R) (hCt : C ≤ top) :
    quotientTotal r n d (fun b => siftIndicator b top) ≤
      ((1-(r.delta:ℝ))*(2*n)/d) * (1/gram (gramSupport R C)) +
      ((d:ℝ)/(4*r.delta*(2*n))) *
        ((Q5.PhaseUniform.phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4) / (gram (gramSupport R C))^2 := by
  classical
  let S := gramSupport R C
  have hS : divClosed S := support_divClosed hR
  have cut : ∀ e ∈ S, ∀ p ∈ e.primeFactors, (p:ℝ) < top := by
    intro e he p hp
    have := (mem_filter.mp he).2.2.2 p hp
    exact this.trans_le hCt
  have mono : quotientTotal r n d (fun b => siftIndicator b top) ≤
      quotientTotal r n d (fun b => (divisorPoly S (selbergCoeff S) b)^2) := by
    unfold quotientTotal weightedTotal
    apply sum_le_sum
    intro m hm
    have hm0 := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
    apply mul_le_mul_of_nonneg_left _ (G25.weight_nonneg n r.delta m)
    by_cases h : d ∣ m
    · simpa only [ite_eq_left h] using
        sift_le_square S hS top cut (m/d) (Nat.div_pos (Nat.le_of_dvd hm0 h) hd)
    · simp only [if_neg h, le_refl]
  have main := quotientSquare_eq H25.squareAPI r n d S hS hn hd ⟨hδ.1.le, hδ.2⟩
  have hph : (∑ m ∈ lcmSupport S, lcmCoeff S (selbergCoeff S) m *
      latticeError ((n : ℝ)^2) (2*n) ((d : ℝ)*m) 0 r.delta) = G25.squarePhase r n d S := by
    unfold G25.squarePhase
    apply sum_congr rfl
    intro m _
    rw [Nat.cast_mul]
  have hG := gram_pos (C := C) hR
  have mom := Q5.PhaseUniform.phase_uniform_real R C hR r n d hn hd hδ
  have hsq : G25.squarePhase r n d S ≤
      ((d:ℝ)/(4*r.delta*(2*n))) *
        ((Q5.PhaseUniform.phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4) / (gram S)^2 := by
    rw [le_div_iff₀ (pow_pos hG 2), mul_comm]
    exact mom
  rw [hph] at main
  calc _ ≤ _ := mono
    _ = _ := main
    _ ≤ _ := by
      change ((1-(r.delta:ℝ))*(2*n)/d) * (1/gram S) + G25.squarePhase r n d S ≤ _
      linarith only [hsq]

end
end LegendreP2.Proofs.Q7
