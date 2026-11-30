import LegendreP2.Proofs.H23.Geometry
import LegendreP2.Proofs.H23.PrimeTable
import LegendreP2.Proofs.G23.Marked

/-! S9 §4. Sum the credit of disjoint inclusive prime buckets on the
same window. Each integer quotient in a credit rounds a reciprocal down. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23 Finset
noncomputable section

structure PricedBucket extends MarkBucket where
  k : ℕ
  den : ℕ
  deriving DecidableEq, Repr

def PricedBucket.credit (b : PricedBucket) : ℚ :=
  (b.w * (b.den : ℚ) / 1000000000000) *
    ((((primeList b.first (b.last + 1)).map (fun p => (1000000000 / p : ℕ))).sum : ℚ) / 1000000000)

def credits (bs : List PricedBucket) : ℚ := (bs.map PricedBucket.credit).sum

private def PricedBucket.primes (b : PricedBucket) : Finset ℕ :=
  (primeList b.first (b.last + 1)).toFinset

private def selected (bs : List PricedBucket) : Finset ℕ :=
  (bs.flatMap (fun b => primeList b.first (b.last + 1))).toFinset

private theorem mem_selected {bs : List PricedBucket} {p : ℕ} :
    p ∈ selected bs ↔ ∃ b ∈ bs, p ∈ primeList b.first (b.last + 1) := by
  simp [selected]

private theorem bucket_sum {H : ℝ} (hH : 0 ≤ H) (bs : List PricedBucket)
    (f : ℕ → ℝ)
    (ho : bs.Pairwise (fun a b => a.last < b.first))
    (hcheck : ∀ b ∈ bs, b.last + 1 ≤ 65536 ∧ 0 ≤ b.w)
    (hf : ∀ b ∈ bs, ∀ p ∈ primeList b.first (b.last + 1),
      (b.w : ℝ) * (H / p * ((b.den : ℝ) / 1000000000000)) ≤ f p) :
    H * (credits bs : ℝ) ≤ ∑ p ∈ selected bs, f p := by
  induction bs with
  | nil => simp [credits, selected]
  | cons b bs ih =>
    have ⟨hord,htail⟩ := List.pairwise_cons.mp ho
    have ⟨hcap,hw⟩ := hcheck b (by simp)
    have hwR : 0 ≤ (b.w : ℝ) := Rat.cast_nonneg.mpr hw
    have tail := ih htail (fun c hc => hcheck c (by simp [hc]))
      (fun c hc => hf c (by simp [hc]))
    have disj : Disjoint b.primes (selected bs) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have hp' := (mem_primeList hcap).mp (List.mem_toFinset.mp hp)
      obtain ⟨c,hc,hpc⟩ := mem_selected.mp hq
      have hc' := (mem_primeList (hcheck c (by simp [hc])).1).mp hpc
      have := hord c hc
      omega
    have hhead : H * (b.credit : ℝ) ≤ ∑ p ∈ b.primes, f p := by
      let K : ℝ := H * (b.w : ℝ) * (b.den : ℝ) / 1000000000000
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have eq : H * (b.credit : ℝ) =
          ∑ p ∈ b.primes, K * (((1000000000 / p : ℕ) : ℝ) / 1000000000) := by
        unfold PricedBucket.credit PricedBucket.primes
        rw [← List.sum_toFinset (fun p : ℕ => (1000000000 / p : ℕ))
          (nodup_primeList b.first (b.last + 1))]
        push_cast
        simp only [K, ← Finset.mul_sum, ← Finset.sum_div]
        ring
      rw [eq]
      apply Finset.sum_le_sum
      intro p hp
      have hm := List.mem_toFinset.mp hp
      have hpos : 0 < (p : ℝ) := by exact_mod_cast ((mem_primeList hcap).mp hm).2.2.pos
      have hr : ((1000000000 / p : ℕ) : ℝ) / 1000000000 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]
        simpa only [one_mul] using
          (show ((1000000000 / p : ℕ) : ℝ) * p ≤ 1000000000 by
            exact_mod_cast Nat.div_mul_le_self 1000000000 p)
      refine (mul_le_mul_of_nonneg_left hr hK).trans ?_
      have h := hf b (by simp) p hm
      convert h using 1 <;> dsimp [K] <;> ring
    have hsel : selected (b :: bs) = b.primes ∪ selected bs := by
      ext p
      simp [selected, PricedBucket.primes]
    rw [hsel, Finset.sum_union disj]
    simpa only [credits, List.map_cons, List.sum_cons, Rat.cast_add, mul_add] using
      add_le_add hhead tail

theorem buckets_lower {i : TagIndex} {s : Slab} {prec n : ℕ} {H : ℝ}
    (bs : List PricedBucket) (hs : s.Valid (tagRow i).band prec) (hL : s.Bounds n)
    (hc : (tagRow i).band.Contains (logX n)) (hH : 0 ≤ H)
    (ho : bs.Pairwise (fun a b => a.last < b.first))
    (hb : ∀ b ∈ bs, b.toMarkBucket.Valid (tagRow i).band s prec ∧ b.last + 1 ≤ 65536)
    (hm : ∀ b ∈ bs, ∀ p ∈ primeList b.first (b.last + 1),
      H / (p : ℝ) * ((b.den : ℝ) / 1000000000000) ≤
        weightedTotal n (tagRow i).band.delta (divisorTarget p ((tagRow i).band.kernel n).Z)) :
    H * (credits bs : ℝ) ≤
      weightedTotal n (tagRow i).band.delta (markedPart ((tagRow i).band.kernel n)) := by
  let r := (tagRow i).band
  let k := r.kernel n
  let mass (p : ℕ) := weightedTotal n r.delta (divisorTarget p k.Z)
  have geo (b : PricedBucket) (hb' : b ∈ bs) (p : ℕ) (hp : p ∈ primeList b.first (b.last+1)) :
      p.Prime ∧ k.z ≤ (p : ℝ) ∧ (p : ℝ) < k.Z ∧ 0 ≤ (b.w : ℝ) ∧ (b.w : ℝ) ≤ k.w p := by
    obtain ⟨hlo, hhi, hpr⟩ := (mem_primeList (hb b hb').2).mp hp
    exact mark_bucket_sound hs (hb b hb').1 hL hpr hlo (by omega)
  have realWeight (p : ℕ) (hp : p ∈ selected bs) : p.Prime ∧ k.z ≤ (p : ℝ) ∧ (p : ℝ) < k.Z := by
    obtain ⟨b,hb',hp'⟩ := mem_selected.mp hp
    obtain ⟨h1,h2,h3,_⟩ := geo b hb' p hp'
    exact ⟨h1,h2,h3⟩
  apply le_trans _ (marked_subsum_lower n r.delta k (selected bs) k.w mass realWeight
    (low_weight_nonneg _ (tagRow_mem i) _ hc)
    (fun p hp => ⟨low_weight_nonneg _ (tagRow_mem i) _ hc _ (realWeight p hp).2.1, le_rfl⟩)
    (fun _ _ => le_rfl))
  apply bucket_sum hH bs _ ho
  · exact fun b h => ⟨(hb b h).2, (hb b h).1.2.2.2.2.1⟩
  · intro b h p hp
    obtain ⟨_,_,_,h0,h1⟩ := geo b h p hp
    exact mul_le_mul h1 (hm b h p hp) (by positivity) (h0.trans h1)

end
end LegendreP2.Proofs.H23
