import LegendreP2.Proofs.G28.OddRates
import LegendreP2.Proofs.G28.PairWindow

/-! S7 EXTENSION_PROOF §IV. Price the remaining Rosser or Selberg marks
in the actual window of modulus qp. The array of secondary supports can
vary with the marked prime. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

def oddMarkedPrimes (k : Greaves) (cut : ℝ) : Finset ℕ :=
  (LegendreInputs.primesLT cut).filter (fun p => k.z ≤ (p:ℝ))

theorem oddMarks_eq_pairs (r : BandRow) (n q : ℕ) (hq : 0 < q) (cut : ℝ) :
    let k := r.kernel n
    quotientTotal r n q (oddRemainingMarks k q cut) =
      ∑ p ∈ oddMarkedPrimes k cut, k.w p *
        quotientTotal r n (q*p) (fun b => siftIndicator b q) := by
  classical
  let k := r.kernel n
  let P := oddMarkedPrimes k cut
  have per (b : ℕ) (hb : b ≠ 0) : oddRemainingMarks k q cut b =
      ∑ p ∈ P, k.w p*(if p ∣ b then siftIndicator (b/p) q else 0) := by
    have eq : primeBand b k.z cut = P.filter (· ∣ b) := by
      ext p
      simp only [P, oddMarkedPrimes, primeBand, mem_filter, Nat.mem_primeFactors,
        LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil,hb,and_true]
      tauto
    simp only [oddRemainingMarks,eq,sum_filter,mul_ite,mul_zero]
  have term (m : ℕ) (hm : m ∈ squareWindow n) :
      (if q ∣ m then oddRemainingMarks k q cut (m/q) else 0) =
        ∑ p ∈ P, k.w p*(if q*p ∣ m then siftIndicator (m/(q*p)) q else 0) := by
    by_cases hd : q ∣ m
    · have hmpos := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
      rw [if_pos hd, per _ (Nat.div_pos (Nat.le_of_dvd hmpos hd) hq).ne']
      simp only [← Nat.dvd_div_iff_mul_dvd hd, Nat.div_div_eq_div_mul]
    · rw [if_neg hd, eq_comm]
      apply sum_eq_zero
      intro p _
      rw [if_neg (fun dv => hd (dvd_trans (dvd_mul_right q p) dv)), mul_zero]
  change quotientTotal r n q (oddRemainingMarks k q cut) = ∑ p ∈ P, _
  unfold quotientTotal weightedTotal
  calc
    _ = ∑ m ∈ squareWindow n, windowWeight n r.delta m *
        ∑ p ∈ P, k.w p*(if q*p ∣ m then siftIndicator (m/(q*p)) q else 0) :=
      sum_congr rfl fun m hm => congrArg (_ * ·) (term m hm)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intros
      ring

/-- The same numerical inner sieve can pay both types of remaining
mark. Gram and lattice capacities are allowed to vary with p. -/
theorem secondarySquares (sq : SelbergAPI) (r : BandRow) (n q : ℕ)
    (P : Finset ℕ) (w : ℕ → ℝ) (S : ℕ → Finset ℕ) (g E : ℕ → ℝ)
    (hn : 0 < n) (hq : 0 < q) (hard : r.delta = 0)
    (positive : ∀ p ∈ P, 0 < p ∧ 0 ≤ w p)
    (closed : ∀ p ∈ P, divClosed (S p))
    (cut : ∀ p ∈ P, ∀ d ∈ S p, ∀ a ∈ d.primeFactors, (a:ℝ) < q)
    (gramPrice : ∀ p ∈ P, 0 < g p ∧ g p ≤ gram (S p))
    (normPrice : ∀ p ∈ P, (∑ m ∈ lcmSupport (S p), |lcmCoeff (S p) (selbergCoeff (S p)) m|) ≤ E p) :
    (∑ p ∈ P, w p * quotientTotal r n (q*p) (fun b => siftIndicator b q)) ≤
      ∑ p ∈ P, w p * ((2*n/(q*p:ℕ))*(1/g p)+ E p) := by
  apply sum_le_sum
  intro p hp
  obtain ⟨pp, wp⟩ := positive p hp
  obtain ⟨gp, G⟩ := gramPrice p hp
  apply mul_le_mul_of_nonneg_left _ wp
  apply (pairSift_le_gram_norm sq _ _ _ _ _ (closed _ hp) hn (Nat.mul_pos hq pp) hard (cut p hp)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le gp G) (by positivity)) (normPrice p hp)

#print axioms oddMarks_eq_pairs
#print axioms secondarySquares
end
end LegendreP2.Proofs.H28
