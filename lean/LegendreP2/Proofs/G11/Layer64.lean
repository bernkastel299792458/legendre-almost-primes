import LegendreP2.Proofs.G11.CompactBridge
import LegendreP2.Proofs.G11.CompactData
import LegendreP2.Proofs.G11.CompactNorm
import LegendreP2.Proofs.G11.EnvelopeTail
import LegendreP2.Proofs.G11.GridQuery

/-! R4, numerical hypothesis of the Rosser envelope in R1 and S9 §3.
The first three rows start the induction. From the fourth row onwards, the
same even and odd profiles are used with a factor of 267/500 per pair. -/

noncomputable section
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

private def profile (n : ℕ) : CompactRow :=
  if n = 1 then .first else if n = 2 then .second else if n = 3 then .third
  else if Odd n then .odd else .even

private def numerator (n : ℕ) : ℕ := if 5 ≤ n ∧ Odd n then 267 else 1
private def denominator (n : ℕ) : ℕ := if 5 ≤ n ∧ Odd n then 500 else 1
private def weight (n : ℕ) : ℝ := (267/500 : ℝ)^((n-4)/2) / 2^320

private theorem next_weight (n : ℕ) : 0 < denominator n ∧
    weight (n+1) = weight n * (numerator n : ℝ) / denominator n := by
  by_cases h : 5 ≤ n ∧ Odd n
  · have ho := Nat.odd_iff.mp h.2
    have eq : (n+1-4)/2 = (n-4)/2+1 := by omega
    refine ⟨by simp [denominator, h], ?_⟩
    simp only [weight, numerator, denominator, if_pos h, Nat.cast_ofNat]
    rw [eq, pow_succ]
    ring
  · have eq : (n+1-4)/2 = (n-4)/2 := by rw [Nat.odd_iff] at h; omega
    refine ⟨by simp [denominator, h], ?_⟩
    simp only [weight, numerator, denominator, if_neg h, eq, Nat.cast_one, mul_one, div_one]

private theorem direct_profiles (n : ℕ) (hn : 1 ≤ n) (hend : n < 64) (j : ℕ)
    (hj : (if Odd (n+1) then 192 else 128) ≤ j) (he : j < (n+3)*64) :
    CompactDirect (profile n) (profile (n+1)) (numerator n) (denominator n) j := by
  have hjmax : j < 4224 := by omega
  rcases lt_or_ge n 4 with h | h
  · interval_cases n
    · exact compact_direct_12 j (by simpa [Nat.odd_iff] using hj) hjmax
    · exact compact_direct_23 j (by simpa [Nat.odd_iff] using hj) hjmax
    · exact compact_direct_3e j (by simpa [Nat.odd_iff] using hj) hjmax
  · have hr {k : ℕ} (hk : 4 ≤ k) : profile k = if Odd k then .odd else .even := by
      simp [profile, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
    rw [hr h, hr (by omega)]
    by_cases ho : Odd n
    · have hno : ¬ Odd (n+1) := by rw [Nat.odd_iff] at *; omega
      have h5 : 5 ≤ n := by rw [Nat.odd_iff] at ho; omega
      simp only [ho, hno, numerator, denominator, h5, and_self, ite_true, ite_false]
      exact compact_direct_oe j (by simpa [hno] using hj) hjmax
    · have ho' : Odd (n+1) := by rw [Nat.odd_iff] at *; omega
      simp only [ho, ho', numerator, denominator, and_false, ite_true, ite_false]
      exact compact_direct_eo j (by simpa [ho'] using hj) hjmax

private theorem short_profiles (n : ℕ) (hn : 1 ≤ n) (ho : Odd (n+1)) (j : ℕ)
    (hj : 64 ≤ j) (he : j < 192) :
    3*100027*64*compactHeight (profile (n+1)) 192 ≤
      100000*j*compactHeight (profile (n+1)) j := by
  by_cases h : n+1 = 3
  · rw [h]
    exact compact_short_3 j hj he
  · have h' : n+1 ≠ 2 := by rw [Nat.odd_iff] at ho; omega
    simp only [profile, show n+1 ≠ 1 by omega, h', h, ho, ite_false, ite_true]
    exact compact_short_o j hj he

/-- One concrete norm bound valid on the whole K interval used in the skeleton. -/
theorem lossLayer64_bound (K : ℝ) (hK : 1 ≤ K ∧ K ≤ 1.00027) :
    ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ (12391163/10^15) * rosserH u := by
  have C := compact_grid_checks K hK (fun n => compactHeight (profile n))
    (fun n => compactSuffix (profile n)) weight numerator denominator
    (fun n => by unfold weight; positivity) (by norm_num [weight])
    (fun n _ _ => next_weight n) (fun n => compact_suffix_step (profile n))
    compact_first direct_profiles (fun n hn _ => short_profiles n hn)
  apply compact_norm64 K (compactHeight .even) compact_end_check
  intro j hj he u hlo hhi
  have h := rosserGrid_sound (by decide : 0 < 64) hK.1 C 64 (by decide) le_rfl j
    (by simpa [Nat.odd_iff] using hj) u hlo hhi
  change lossLayer K 64 u ≤ ((267/500 : ℝ)^30 / 2^320) * (compactHeight .even j : ℝ) at h
  exact h.trans_eq (by ring)

/-- Price at the original grid and scale, including all remaining layers of
the selected parity. The level used for the table and the tail is the same. -/
theorem envelope_table_bound (side : TreeSide) (K : ℚ) (s : ℝ) (j : ℕ)
    (hK : 1 ≤ K ∧ K ≤ 100027/100000)
    (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) :
    layerSum side (K : ℝ) s j ≤
      (roundedLayerSum side 2048 (2^180) K ⌊(2048:ℝ)*s⌋₊ 64 : ℝ) +
        (12391163/10^15) * rosserH s *
          (if side = .lower then (0.99:ℝ)^2 else 0.99)/(1-0.99^2) := by
  have hK' : 1 ≤ (K : ℝ) ∧ (K : ℝ) ≤ 1.00027 := by
    constructor
    · exact_mod_cast hK.1
    · have h : (K : ℝ) ≤ ((100027/100000 : ℚ) : ℝ) := Rat.cast_le.mpr hK.2
      push_cast at h
      linarith
  exact (envelope_tail side _ s _ j hK' hs (by norm_num) (lossLayer64_bound _ hK')).trans
    (add_le_add_left (layerSum_le_rounded side K s 2048 (2^180) 64
      (by decide) (by positivity) hK.1 hs) _)

end LegendreP2.Proofs.G11
