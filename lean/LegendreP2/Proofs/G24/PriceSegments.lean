import LegendreP2.Proofs.G24.FrozenCap
import LegendreP2.Proofs.G24.SmallPrimeData

/-! S9 PROOF §6. Sum nonnegative charges over the common prime-counting
partition. Each price uses the log bucket containing the last integer. -/
namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

def TagCell.segmentWeight (c : TagCell) (r : BandRow) (hi : ℕ) : ℕ :=
  let j := logSearch (hi-1) 8 0
  let W := r.U-r.V
  let w := if hi-1 ≤ logThreshold j then min W (((j:ℚ)/16)/(r.tau*c.lo) - r.V) else W
  ⌈1048576 * max 0 w⌉₊

theorem TagCell.price_le_segmentWeight (c : TagCell) (r : BandRow) {p hi : ℕ}
    (hp : p < hi) (hlo : 0 < r.tau*c.lo) :
    c.price r p ≤ (c.segmentWeight r hi : ℚ)/1048576 := by
  unfold TagCell.price TagCell.segmentWeight
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Nat.cast_le.mpr
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le_max_left
  split
  next h =>
    apply min_le_min_left
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ hlo.le
    exact gridLogUpper_le_bucket _ _ _ (logSearch_index_lt _) ((by omega : p ≤ hi-1).trans h)
  next => exact min_le_left _ _

def segCount (i : ℕ) : ℕ := smallPrimePrefix (i+1) - smallPrimePrefix i

private def prefixSearch (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => min a smallPrimeLastIndex
  | k+1, a =>
    if m ≤ smallPrimeQuery (min (a+2^k-1) smallPrimeLastIndex) then prefixSearch m k a
    else prefixSearch m k (a+2^k)

def primePrefixUpper (m : ℕ) : ℕ :=
  let i := min (prefixSearch m 13 0) smallPrimeLastIndex
  if m ≤ smallPrimeQuery i then smallPrimePrefix i else m

theorem primePrefix_le_upper (m : ℕ) : primePrefix m ≤ primePrefixUpper m := by
  unfold primePrefixUpper
  dsimp only
  split
  next h =>
    rw [smallPrimePrefix_sound _ (Nat.min_le_right ..)]
    exact primePrefix_mono h
  next =>
    exact primePrefix_le_self m

theorem smallSegments_sum_le (S : Finset ℕ) (f : ℕ → ℚ) (g : ℕ → ℚ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hbound : ∀ p ∈ S, p < smallPrimeQuery smallPrimeLastIndex)
    (hg : ∀ i < smallPrimeLastIndex, 0 ≤ g i)
    (hterm : ∀ i < smallPrimeLastIndex, ∀ p ∈ S, smallPrimeQuery i ≤ p →
      p < smallPrimeQuery (i+1) → f p ≤ g i) :
    (∑ p ∈ S, f p) ≤ ∑ i ∈ range smallPrimeLastIndex, (segCount i : ℚ) * g i := by
  classical
  let H (k) := S.filter fun p => p < smallPrimeQuery k
  have byIndex (k : ℕ) (hk : k ≤ smallPrimeLastIndex) :
      ∑ p ∈ H k, f p ≤ ∑ i ∈ range k, (segCount i : ℚ) * g i := by
    induction k with
    | zero => simp [H, smallPrimeQuery_zero]
    | succ i ih =>
      have hi : i < smallPrimeLastIndex := hk
      have hq := smallPrimeQuery_mono (show i ∈ Set.Iic smallPrimeLastIndex from hi.le)
        (show i+1 ∈ Set.Iic smallPrimeLastIndex from hk) (Nat.le_succ i)
      let A := S.filter fun p => smallPrimeQuery i ≤ p ∧ p < smallPrimeQuery (i+1)
      have union : H i ∪ A = H (i+1) := by
        ext p
        simp only [H,A, mem_union,mem_filter]
        constructor
        · rintro (⟨hs,hl⟩|⟨hs,_,hr⟩)
          · exact ⟨hs, hl.trans_le hq⟩
          · exact ⟨hs,hr⟩
        · rintro ⟨hs,hr⟩
          by_cases hl : p < smallPrimeQuery i
          · exact Or.inl ⟨hs,hl⟩
          · exact Or.inr ⟨hs,le_of_not_gt hl,hr⟩
      have dj : Disjoint (H i) A := by
        apply disjoint_left.mpr
        intro p hp ha
        exact (not_lt_of_ge (mem_filter.mp ha).2.1) (mem_filter.mp hp).2
      have hcnt : A.card ≤ segCount i := by
        by_cases hv : smallPrimeQuery (i+1) = 0
        · have hem : A = ∅ := by simp [A,hv]
          simp [hem]
        have sub : A ⊆ (Nat.primesLE (smallPrimeQuery (i+1)-1)).filter (smallPrimeQuery i ≤ ·) := by
          intro p hp
          obtain ⟨hs,hl,hr⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hprime p hs⟩,hl⟩
        apply (card_le_card sub).trans
        have h := primeBand_card_le (smallPrimeQuery i) (smallPrimeQuery (i+1)-1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ smallPrimeQuery (i+1))] at h
        simpa only [segCount, smallPrimePrefix_sound i hi.le, smallPrimePrefix_sound (i+1) hk] using h
      rw [← union, sum_union dj, sum_range_succ]
      apply add_le_add (ih hi.le)
      calc
        _ ≤ ∑ _p ∈ A, g i := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hs,hl,hr⟩ := mem_filter.mp hp
          exact hterm i hi p hs hl hr
        _ = (A.card:ℚ)*g i := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) (hg i hi)
  have heq : H smallPrimeLastIndex = S := filter_eq_self.mpr hbound
  simpa only [heq] using byIndex _ (Nat.le_refl smallPrimeLastIndex)

end LegendreP2.Proofs.G24
