import LegendreP2.Proofs.G28.Square
import LegendreP2.Proofs.G28.AnalyticWheel

/-! S5 ASSEMBLY §2 and S7 EXTENSION_PROOF §IV. Reindex the genuinely
unpaid marks by their prime before choosing an inner Selberg square.
The sifted inner variable is m/(qp), also for repeated prime factors. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

def pairPrimes (k : Skeleton.Greaves) (q : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun p => p.Prime ∧ k.z ≤ p ∧ (p:ℝ) < k.cut q

def pairWeight (k : Skeleton.Greaves) (q : ℕ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  max 0 (k.w p - (k.W-k.w q)*(1+selbergCoeff S p)^2)

/-- The cost remaining in SquareTariff is a sum of actual sifted windows
of modulus qp. Unsupported primes are fully paid by the primary square. -/
theorem remainingMarks_eq_pairs (r : BandRow) (n q : ℕ) (S : Finset ℕ)
    (hk : (r.kernel n).Valid) (hq : 0 < q) :
    let k := r.kernel n
    quotientTotal r n q (remainingMarks k q S) =
      ∑ p ∈ pairPrimes k q S, pairWeight k q S p *
        quotientTotal r n (q*p) (fun b => siftIndicator b q) := by
  classical
  let k := r.kernel n
  let P := pairPrimes k q S
  let W := pairWeight k q S
  have per (b : ℕ) (hb : b ≠ 0) : remainingMarks k q S b =
      ∑ p ∈ P, W p * (if p ∣ b then siftIndicator (b/p) q else 0) := by
    let B := primeBand b k.z (k.cut q)
    have eq : B.filter (· ∈ S) = P.filter (· ∣ b) := by
      ext p
      simp only [B, P, primeBand, pairPrimes, mem_filter, Nat.mem_primeFactors, hb, and_true]
      tauto
    have remove (p : ℕ) (hp : p ∈ B) (hout : p ∉ S) :
        max 0 (k.w p-(k.W-k.w q)*(1+(if p ∈ S then selbergCoeff S p else 0))^2) = 0 := by
      obtain ⟨hd,hz,hcut⟩ := mem_filter.mp hp
      have h := twice_mark_weight_le k hk.base hk.balance p q (Nat.pos_of_mem_primeFactors hd) hq hz hcut
      have h0 : 0 ≤ k.W-k.w q := sub_nonneg.mpr (min_le_left _ _)
      rw [if_neg hout, add_zero, one_pow, mul_one, max_eq_left]
      linarith
    let f := fun p : ℕ => max 0 (k.w p-(k.W-k.w q)*(1+(if p ∈ S then selbergCoeff S p else 0))^2) *
        siftIndicator (b/p) q
    calc
      _ = ∑ p ∈ B.filter (· ∈ S), f p :=
        (sum_subset (filter_subset _ _) (by
          intro p hp hnot
          simp only [mem_filter, hp, true_and] at hnot
          simp [f, remove p hp hnot])).symm
      _ = ∑ p ∈ B.filter (· ∈ S), W p*siftIndicator (b/p) q :=
        sum_congr rfl fun p hp => by simp [f,W,pairWeight,(mem_filter.mp hp).2]
      _ = _ := by rw [eq, sum_filter]; apply sum_congr rfl; intro p hp; split <;> simp_all
  have term (m : ℕ) (hm : m ∈ squareWindow n) :
      (if q ∣ m then remainingMarks k q S (m/q) else 0) =
        ∑ p ∈ P, W p*(if q*p ∣ m then siftIndicator (m/(q*p)) q else 0) := by
    by_cases hd : q ∣ m
    · have hmpos := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
      rw [if_pos hd, per _ (Nat.div_pos (Nat.le_of_dvd hmpos hd) hq).ne']
      simp only [← Nat.dvd_div_iff_mul_dvd hd, Nat.div_div_eq_div_mul]
    · rw [if_neg hd, eq_comm]
      apply sum_eq_zero
      intro p _
      rw [if_neg (fun h => hd (dvd_trans (dvd_mul_right q p) h)), mul_zero]
  dsimp only
  unfold quotientTotal weightedTotal
  change (∑ m ∈ squareWindow n, _ * (if q ∣ m then remainingMarks k q S (m/q) else 0)) =
    ∑ p ∈ P, W p*_
  calc
    _ = ∑ m ∈ squareWindow n, windowWeight n r.delta m *
        ∑ p ∈ P, W p*(if q*p ∣ m then siftIndicator (m/(q*p)) q else 0) :=
      sum_congr rfl fun m hm => congrArg (_ * ·) (term m hm)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro p hp
      apply sum_congr rfl; intros
      ring

#print axioms remainingMarks_eq_pairs

/-- The inner square on m/(qp) pays its Gram main term and the absolute
lcm norm. On a hard window every lattice discrepancy has modulus ≤ 1. -/
theorem pairSift_le_gram_norm (sq : SelbergAPI) (r : BandRow) (n d : ℕ) (top : ℝ)
    (S : Finset ℕ) (hS : divClosed S) (hn : 0 < n) (hd : 0 < d) (hard : r.delta = 0)
    (cut : ∀ e ∈ S, ∀ p ∈ e.primeFactors, (p:ℝ) < top) :
    quotientTotal r n d (fun b => siftIndicator b top) ≤
      (2*n/d)*(1/gram S) + ∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l| := by
  classical
  have point (b : ℕ) (hb : 0 < b) :
      siftIndicator b top ≤ (divisorPoly S (selbergCoeff S) b)^2 := by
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
      simp [divisorPoly, filt, (sq.optimal S hS).1]
    · exact sq_nonneg _
  have mono : quotientTotal r n d (fun b => siftIndicator b top) ≤
      quotientTotal r n d (fun b => (divisorPoly S (selbergCoeff S) b)^2) := by
    unfold quotientTotal weightedTotal
    apply sum_le_sum
    intro m hm
    have hm0 := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
    simp only [hard, Rat.cast_zero, windowWeight, ite_eq_left hm, ite_true, one_mul]
    by_cases h : d ∣ m
    · simpa only [ite_eq_left h] using point (m/d) (Nat.div_pos (Nat.le_of_dvd hm0 h) hd)
    · simp only [ite_eq_right h, le_refl]
  have hz : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by rw [hard]; norm_num
  have main := quotientSquare_eq sq r n d S hS hn hd hz
  rw [hard] at main
  simp only [Rat.cast_zero, sub_zero, one_mul] at main
  apply mono.trans
  calc
    _ = _ := main
    _ ≤ _ := by
      apply add_le_add_right
      apply sum_le_sum
      intro l _
      let E := latticeError ((n:ℝ)^2) (2*n) ((d:ℝ)*l) 0 0
      have hE : |E| ≤ 1 := by
        simp only [E, latticeError, ite_true]
        apply abs_le.mpr
        constructor
        all_goals linarith only [Int.fract_lt_one (((n:ℝ)^2)/((d:ℝ)*l)+0),
            Int.fract_nonneg (((n:ℝ)^2)/((d:ℝ)*l)+0),
            Int.fract_lt_one ((((n:ℝ)^2+2*n)/((d:ℝ)*l))+0),
            Int.fract_nonneg ((((n:ℝ)^2+2*n)/((d:ℝ)*l))+0)]
      calc
        _ ≤ |lcmCoeff S (selbergCoeff S) l * E| := le_abs_self _
        _ ≤ _ := by simpa only [abs_mul, mul_one] using
            mul_le_mul_of_nonneg_left hE (abs_nonneg (lcmCoeff S (selbergCoeff S) l))

#print axioms pairSift_le_gram_norm
end
end LegendreP2.Proofs.G28
