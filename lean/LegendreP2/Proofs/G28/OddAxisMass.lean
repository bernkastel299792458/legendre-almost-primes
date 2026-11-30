import LegendreP2.Proofs.G28.OddSupport

/-! S7 odd Fourier DC. Count the nonzero mean coefficients on the odd
axis and the exterior primes in the actual left-closed half-open boxes. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton LegendreInputs Finset
noncomputable section

theorem oddAxis_mass (rs : RosserAPI) (z Y : ℝ) (hY : 1000 ≤ Y) :
    (∑ d ∈ oddModuli z, |oddAxisCoeff 463181 z Y d|) ≤ (51/100)*(0.10331*Y) := by
  let D := (0.10331:ℝ)*Y
  let M := (oddModuli z).filter (fun d : ℕ => (d:ℝ) < D)
  have sub : M ⊆ oddModuli z := filter_subset _ _
  have restrict : (∑ d ∈ oddModuli z, |oddAxisCoeff 463181 z Y d|) =
      ∑ d ∈ M, |oddAxisCoeff 463181 z Y d| := by
    symm
    apply sum_subset sub
    intro d hd hout
    have high : D ≤ d := le_of_not_gt fun low => hout (mem_filter.mpr ⟨hd, low⟩)
    rw [oddAxis_support rs z Y (by linarith) d hd high, abs_zero]
  have count : M.card ≤ (range ⌈D/2⌉₊).card := by
    apply card_le_card_of_injOn (fun d => d/2)
    · intro d hd
      apply mem_range.mpr
      apply Nat.lt_ceil.mpr
      have h : ((d/2*2 : ℕ) : ℝ) ≤ (d:ℝ) := by exact_mod_cast Nat.div_mul_le_self d 2
      push_cast at h
      linarith only [h, (mem_filter.mp hd).2]
    · intro a ha b hb heq
      have h1 := Nat.odd_iff.mp (oddModuli_odd (sub ha))
      have h2 := Nat.odd_iff.mp (oddModuli_odd (sub hb))
      dsimp at heq
      omega
  rw [card_range] at count
  have count' : (M.card:ℝ) ≤ (⌈D/2⌉₊:ℝ) := by exact_mod_cast count
  rw [restrict]
  calc
    _ ≤ ∑ _d ∈ M, (1:ℝ) := sum_le_sum fun d _ => oddMeanCoeff_abs_le ..
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have hp : 0 < Y := by linarith
      have h := Nat.ceil_lt_add_one (a := D/2) (by dsimp [D]; positivity)
      dsimp [D] at *
      linarith only [h, count', hY]

def dyadicMass : ℕ → ℚ
  | 0 => 0
  | m+1 => 1 + dyadicMass m/2

private theorem dyadicMass_nonneg (m : ℕ) : 0 ≤ dyadicMass m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [dyadicMass]; positivity

private theorem monoPrefix {x y : ℝ} (h : x ≤ y) : primesLT x ⊆ primesLT y := by
  intro q hq
  obtain ⟨hlo, hp⟩ := Nat.mem_primesBelow.mp hq
  exact Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Nat.lt_ceil.mp hlo).trans_le h), hp⟩

theorem dyadicPrime_count (h : PrimeEstimates) (lo U s : ℝ) (m : ℕ)
    (hp : 0 < lo) (hu : 0 < U) (hs : 23 ≤ s) (bs : s ≤ Real.log (lo/2))
    (cover : U/2^m ≤ lo) (ord : lo ≤ U) :
    (((primesLT U).filter (fun q : ℕ => lo ≤ (q:ℝ))).card:ℝ) ≤
      U*(1/(2*s)+(42/100)/s^3)*(dyadicMass m:ℝ) := by
  let C := 1/(2*s)+(42/100)/s^3
  have cpos : 0 ≤ C := by
    have s_pos : 0 < s := by linarith
    dsimp [C]
    positivity
  have count (k : ℕ) (u : ℝ) (up : 0 < u) (low : u/2^k ≤ lo) :
      ((primesLT u).card:ℝ) ≤ (primesLT lo).card + u*C*(dyadicMass k:ℝ) := by
    induction k generalizing u with
    | zero =>
      simp only [pow_zero, div_one] at low
      simpa [dyadicMass] using (show ((primesLT u).card:ℝ) ≤ (primesLT lo).card by
        exact_mod_cast card_le_card (monoPrefix low))
    | succ k ih =>
      by_cases below : u ≤ lo
      · have hle : ((primesLT u).card:ℝ) ≤ (primesLT lo).card := by exact_mod_cast card_le_card (monoPrefix below)
        exact hle.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg up.le cpos)
          (Rat.cast_nonneg.mpr (dyadicMass_nonneg (k+1)))))
      have low' : u/2/2^k ≤ lo := by simpa only [div_div, pow_succ'] using low
      have mid := ih (u/2) (by positivity) low'
      have bs' : s ≤ Real.log (u/2) := bs.trans (Real.log_le_log (by positivity) (by linarith))
      have box := h.halfBox u s hs bs' up
      change ((primesLT u).card:ℝ) - (primesLT (u/2)).card ≤ u*C at box
      simp only [dyadicMass, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
      linarith only [mid,box]
  have diff : (primesLT U).filter (fun q : ℕ => lo ≤ (q:ℝ)) = primesLT U \ primesLT lo := by
    ext q
    simp only [mem_filter, mem_sdiff, primesLT, Nat.mem_primesBelow, Nat.lt_ceil]
    constructor
    · rintro ⟨h,l⟩; exact ⟨h, fun t => l.not_gt t.1⟩
    · rintro ⟨h,t⟩; exact ⟨h, le_of_not_gt fun lt => t ⟨lt,h.2⟩⟩
  rw [diff, card_sdiff_of_subset (monoPrefix ord), Nat.cast_sub (card_le_card (monoPrefix ord))]
  exact sub_le_iff_le_add'.mpr (count m U hu cover)

end
end LegendreP2.Proofs.G28
