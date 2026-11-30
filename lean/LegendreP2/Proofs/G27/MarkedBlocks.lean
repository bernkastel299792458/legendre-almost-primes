import LegendreP2.Proofs.G27.MarkedGrid
import LegendreP2.Proofs.G27.TightPrimePaid

/-! S7 EXTENSION_PROOF §4. For each of the 36 absolute fine cells the
lower Rosser density is taken at the fine upper endpoint. The remaining
12 coarse blocks have a common tag function and level throughout the
block. Their Fourier charges retain the sign of the odd-lattice error. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def markedBlockPrimes (i : Fin 15) (n : ℕ) :=
  (tightMarkedAxis n).filter fun p => (tightPrice tightMarkedCells n p).group = i

def MarkedFineFloor (n : ℕ) (e : MarkedInterval) (tags : ℕ → ℝ) (Y : ℝ) : Prop :=
  tightRow.unitMass n * (tightMoney e.2.mainNum : ℝ) ≤ (markedWeight e.1:ℝ) *
    ((n:ℝ) * densityMain .lower (oddPrimes (tightRow.kernel n).Z) tags Y)

def MarkedAbsFine (e : MarkedInterval) : Prop := OnRow tightRow fun n =>
  let Y := markedLevel n (317/678) e.2.hi
  ∃ tags : ℕ → ℝ, ModulusCap .lower tags (tightRow.kernel n).Z Y (0.10331*Y) ∧
    MarkedFineFloor n e tags Y

def markedCommonLevel (i : Fin 15) (n : ℕ) :=
  markedLevel n (markedBlockTotal i) (markedBlockHi i)

def MarkedFourierDensity (i : Fin 15) : Prop := OnRow tightRow fun n =>
  let Y := markedCommonLevel i n
  ∃ tags : ℕ → ℝ, ModulusCap .lower tags (tightRow.kernel n).Z Y (0.10331*Y) ∧
    ∀ e ∈ markedEntries, e.2.group = i → MarkedFineFloor n e tags Y

def MarkedFourierError (i : Fin 15) : Prop := OnRow tightRow fun n =>
  let Y := markedCommonLevel i n
  ∀ tags : ℕ → ℝ, ModulusCap .lower tags (tightRow.kernel n).Z Y (0.10331*Y) →
    (∑ p ∈ markedBlockPrimes i n, -(markedWeight (markedAt n p).1:ℝ) *
      treeLatticeError .lower n 0 p (tightRow.kernel n).Z tags Y) ≤
      tightRow.unitMass n * (tightMarkedFee i:ℝ)

private theorem marked_floor_per_prime (n p : ℕ) (hp : 0 < p) (tags : ℕ → ℝ) (Y : ℝ)
    (main : MarkedFineFloor n (markedAt n p) tags Y) :
    tightIdeal n p (tightPrice tightMarkedCells n p).mainNum ≤
      (markedWeight (markedAt n p).1:ℝ) * ((n/p:ℝ) *
        densityMain .lower (oddPrimes (tightRow.kernel n).Z) tags Y) := by
  have h := div_le_div_of_nonneg_right main (Nat.cast_nonneg (α := ℝ) p)
  apply h.trans_eq
  ring

private theorem marked_ideal_nonneg (n p m : ℕ) (hc : tightRow.Contains (logX n)) :
    0 ≤ tightIdeal n p m := by
  have hL := hc.1
  rw [show tightRow.lo = 339 from rfl, Rat.cast_ofNat] at hL
  have hL0 : 0 ≤ logX n := by linarith
  simp only [tightIdeal, tightMoney, BandRow.unitMass, show tightRow.tau = 13/25 by rfl,
    show tightRow.delta = 0 by rfl, Rat.cast_zero, sub_zero, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_pow]
  positivity

theorem markedAbsDensity_of_fine (i : Fin 15) (hi : i.val < 3)
    (jobs : ∀ e ∈ markedEntries, e.2.group = i → MarkedAbsFine e) : TightAbsDensity i := by
  intro n hn hc p hp hpi
  let e := markedAt n p
  obtain ⟨hm, ha, _, _, hcapA, hlevel⟩ := markedGrid_at n p hc hp
  obtain ⟨tags, hs, hd⟩ := jobs e hm hpi n hn hc
  let Y := markedLevel n (317/678) e.2.hi
  refine ⟨Y, tags, (Real.exp_pos _).le, hlevel, hs, ?_⟩
  have hprime := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  have hf := marked_floor_per_prime n p hprime.pos tags Y hd
  have hpos : (0:ℝ) < markedWeight e.1 := Rat.cast_pos.mpr ha
  have hprod := (marked_ideal_nonneg n p _ hc).trans hf
  have hmain : 0 ≤ (n/p:ℝ)*densityMain .lower (oddPrimes (tightRow.kernel n).Z) tags Y := by
    by_contra! hneg
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hpos hneg)
  exact hf.trans (mul_le_mul_of_nonneg_right (hcapA (hpi ▸ hi)) hmain)

theorem markedFourierCell (rs : RosserAPI) (residue : type_of% residue_mass) (i : Fin 15)
    (density : MarkedFourierDensity i) (fourier : MarkedFourierError i) : OnRow tightRow fun n =>
    (∑ p ∈ markedBlockPrimes i n, (tightIdeal n p (tightPrice tightMarkedCells n p).mainNum -
      tightMarkedTerm n p - tightIdeal n p (tightPrice tightMarkedCells n p).absNum)) ≤
      tightRow.unitMass n * (tightMarkedFee i : ℝ) := by
  intro n hn hc
  obtain ⟨tags, hcap, hmain⟩ := density n hn hc
  apply le_trans _ (fourier n hn hc tags hcap)
  apply sum_le_sum
  intro p hp
  obtain ⟨hp, hpi⟩ := mem_filter.mp hp
  obtain ⟨he, ha, hw, _, _, _⟩ := markedGrid_at n p hc hp
  have hprime := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  let Y := markedCommonLevel i n
  have hf := marked_floor_per_prime n p hprime.pos tags Y (hmain _ he hpi)
  have ht := (quotientTree_bounds rs n 0 p (tightRow.kernel n).Z tags Y (markedAboveTwo n hc)).1
  rw [quotientTree_expansion residue .lower _ _ _ _ _ _ hn hprime.pos (by norm_num)] at ht
  norm_num only [sub_zero, one_mul] at ht
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hs : 0 ≤ quotientSift n 0 p (tightRow.kernel n).Z := by
    unfold quotientSift weightedTotal
    apply sum_nonneg
    intro m _
    simp only [windowWeight, ite_true]
    unfold siftIndicator
    split_ifs <;> norm_num
  unfold tightMarkedTerm
  rw [show tightRow.delta = 0 from rfl, Rat.cast_zero]
  linarith only [hf, mul_le_mul_of_nonneg_left ht (Rat.cast_pos.mpr ha).le,
    mul_le_mul_of_nonneg_right hw hs, marked_ideal_nonneg n p (tightPrice tightMarkedCells n p).absNum hc]

structure MarkedSieveJobs : Prop where
  absolute : ∀ e ∈ markedEntries, e.2.group.val < 3 → MarkedAbsFine e
  density : ∀ i : Fin 15, 3 ≤ i.val → MarkedFourierDensity i
  fourier : ∀ i : Fin 15, 3 ≤ i.val → MarkedFourierError i

theorem markedRemaining_of_sieve (rs : RosserAPI) (residue : type_of% residue_mass)
    (jobs : MarkedSieveJobs) : TightMarkedRemaining := by
  constructor
  intro i
  by_cases h : i.val < 3
  · exact tightAbsoluteCell rs residue i h (markedAbsDensity_of_fine i h
      (fun e he hi => jobs.absolute e he (hi ▸ h)))
  · exact markedFourierCell rs residue i (jobs.density i (le_of_not_gt h))
      (jobs.fourier i (le_of_not_gt h))

end LegendreP2.Proofs.G27
