import LegendreP2.Proofs.G24.SmallLedger
import LegendreP2.Proofs.G24.SmallSegmentData

/-! S9 PROOF §6. Evaluate the fixed-point charges using nonempty prime
intervals only. A per-cell integer affine function bounds the 256 possible
bucket weights, so the final accumulation needs integer operations only. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

structure SmallLine where
  gain : ℕ
  bias : ℕ
  denom : ℕ
  cap : ℕ

def SmallLine.val (l : SmallLine) (j : ℕ) : ℕ :=
  min l.cap ((l.gain*j + l.denom-1-l.bias) / l.denom)

def SmallLine.OK (l : SmallLine) (c : TagCell) (r : BandRow) : Prop :=
  ∀ j : Fin 256,
    ⌈1048576 * max 0 (min (r.U-r.V) (((j:ℚ)/16)/(r.tau*c.lo)-r.V))⌉₊ ≤ l.val j

instance (l : SmallLine) (c : TagCell) (r : BandRow) : Decidable (l.OK c r) := by
  unfold SmallLine.OK
  infer_instance

/-- Comparing slopes and intercepts once handles every log bucket on a cell. -/
theorem SmallLine.ok_of_params (l : SmallLine) (c : TagCell) (r : BandRow)
    (hd : 0 < l.denom) (hl : 0 < r.tau*c.lo)
    (ha : (1048576:ℚ)/(16*(r.tau*c.lo)) ≤ (l.gain:ℚ)/l.denom)
    (hb : (l.bias:ℚ)/l.denom ≤ 1048576*r.V)
    (hcap : 1048576*(r.U-r.V) ≤ (l.cap:ℚ)) : l.OK c r := by
  intro j
  let m := (l.gain*j.val+l.denom-1-l.bias)/l.denom
  have hnat : l.gain*j.val ≤ l.bias + l.denom*m := by
    by_cases hx : l.bias ≤ l.gain*j.val
    · have hceil : (l.gain*j.val-l.bias) ⌈/⌉ l.denom = m := by
        change (l.gain*j.val-l.bias+l.denom-1)/l.denom = _
        dsimp only [m]
        congr 1
        omega
      have hv := (ceilDiv_le_iff_le_mul hd).mp hceil.le
      omega
    · omega
  have hdq : 0 < (l.denom:ℚ) := by exact_mod_cast hd
  have hreal : ((l.gain:ℚ)*j.val-l.bias)/l.denom ≤ m := by
    apply (div_le_iff₀ hdq).mpr
    have z : (l.gain:ℚ)*j.val ≤ l.bias + l.denom*(m:ℚ) := by exact_mod_cast hnat
    linarith only [z]
  have ht : 1048576*(((j.val:ℚ)/16)/(r.tau*c.lo)-r.V) ≤ (m:ℚ) := by
    calc
      _ = (1048576/(16*(r.tau*c.lo)))*(j.val:ℚ)-1048576*r.V := by
        field_simp [hl.ne'] <;> ring
      _ ≤ (l.gain/l.denom:ℚ)*j.val-l.bias/l.denom :=
        sub_le_sub (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) hb
      _ = ((l.gain:ℚ)*j.val-l.bias)/l.denom := by ring
      _ ≤ _ := hreal
  apply Nat.ceil_le.mpr
  change _ ≤ ((min l.cap m : ℕ):ℚ)
  rw [Nat.cast_min, mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 1048576),
    mul_zero, max_le_iff]
  refine ⟨le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_min ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hcap
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ht

def quickSmallCost (c : TagCell) (l : SmallLine) (s : SmallSeg) : ℕ :=
  if c.cut+1 < s.hi then
    let small := if s.lo ≤ c.T then c.segmentPositions s.lo s.hi else 0
    let prime := if s.lo ≤ c.last then 1 else 0
    let pair := if s.lo ≤ Nat.sqrt c.last then
      primePrefixUpper (c.last / max 1 s.lo + 1) - s.before else 0
    s.count * (small+prime+pair) * l.val s.bucket
  else 0

private theorem smallUnits_factor (c : TagCell) (r : BandRow) (i : ℕ) :
    smallUnits c r i =
      segCount i * ((if c.cut+1 < smallPrimeQuery (i+1) ∧ smallPrimeQuery i ≤ c.T then
        c.segmentPositions (smallPrimeQuery i) (smallPrimeQuery (i+1)) else 0) +
          cofactorMult c i) * c.segmentWeight r (smallPrimeQuery (i+1)) := by
  simp only [smallUnits,primeUnits,primeSegmentCost,cofactorUnits_eq]
  split <;> ring

private theorem smallCost_le (c : TagCell) (r : BandRow) (l : SmallLine) (h : l.OK c r)
    (i : ℕ) (s : SmallSeg) (hs : s.Valid i) :
    smallUnits c r i ≤ quickSmallCost c l s := by
  obtain ⟨_,hlo,hhi,hcnt,hpre,hidx,hfit⟩ := hs
  have wgt : c.segmentWeight r s.hi ≤ l.val s.bucket := by
    unfold TagCell.segmentWeight
    dsimp only
    rw [← hidx, ite_eq_left hfit]
    exact h ⟨s.bucket, hidx ▸ logSearch_index_lt _⟩
  rw [smallUnits_factor,cofactorMult_formula,←hlo,←hhi,←hcnt,←hpre]
  unfold quickSmallCost
  by_cases ha : c.cut+1 < s.hi
  · simp only [ha, true_and, ite_true, ← Nat.add_assoc]
    exact Nat.mul_le_mul_left _ wgt
  · simp [ha]

def smallAcc (c : TagCell) (l : SmallLine) : ℕ → ℕ
  | 0 => 0
  | k+1 => smallAcc c l k + quickSmallCost c l (smallSeg k)

private theorem smallAcc_eq (c : TagCell) (l : SmallLine) (k : ℕ) :
    smallAcc c l k = ∑ j ∈ range k, quickSmallCost c l (smallSeg j) := by
  induction k with
  | zero => simp [smallAcc]
  | succ k ih => rw [smallAcc,ih,sum_range_succ]

set_option maxRecDepth 12000 in
theorem smallUnits_le_acc (r : BandRow) (c : TagCell) (l : SmallLine) (h : l.OK c r) :
    (∑ i ∈ range smallPrimeLastIndex, smallUnits c r i) ≤ smallAcc c l smallActiveCount := by
  classical
  let S := (range smallPrimeLastIndex).filter (fun i => segCount i ≠ 0)
  have trace (i : ℕ) (hi : i ∈ S) := (smallSeg_checked ⟨i, mem_range.mp (mem_filter.mp hi).1⟩
    ).resolve_left (mem_filter.mp hi).2
  have reduced : (∑ i ∈ S, smallUnits c r i) = ∑ i ∈ range smallPrimeLastIndex, smallUnits c r i := by
    apply sum_subset (filter_subset ..)
    intro i hi hn
    have hz : segCount i = 0 := by
      by_contra! hne
      exact hn (mem_filter.mpr ⟨hi,hne⟩)
    rw [smallUnits_factor,hz,zero_mul,zero_mul]
  rw [←reduced,smallAcc_eq]
  apply sum_le_sum_of_injOn smallSegmentRank
  · intro i hi j hj e
    exact (trace i hi).2.1.symm.trans
      ((congrArg (fun k => (smallSeg k).index) e).trans (trace j hj).2.1)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (trace i hi).1
  · intro i hi
    exact smallCost_le c r l h i _ (trace i hi).2
  · exact fun _ _ _ => Nat.zero_le _

theorem TagCell.paid_of_line (c : TagCell) (r : BandRow) (b : ℚ) (l : SmallLine)
    (h : l.OK c r) (hM : c.M=2310) (hlo : 0 < r.tau*c.lo) (hhi : 0 ≤ r.tau*c.hi)
    (hp : c.T < smallPrimeQuery smallPrimeLastIndex)
    (hj : c.last < smallPrimeQuery smallPrimeLastIndex) (hcube : c.last < (c.cut+1)^3)
    (hsum : ((smallAcc c l smallActiveCount : ℚ)/1048576) * (r.tau*c.hi) ≤
      (1-r.delta)*(2*(c.minN:ℚ))*b) : c.Paid r b := by
  apply c.paid_of_smallUnits r b smallPrimeLastIndex hM hlo hhi le_rfl hp hj hcube
  apply le_trans _ hsum
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (smallUnits_le_acc r c l h)) (by norm_num)) hhi

end LegendreP2.Proofs.G24
