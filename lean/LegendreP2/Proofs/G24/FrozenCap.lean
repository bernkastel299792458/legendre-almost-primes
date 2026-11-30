import LegendreP2.Proofs.G24.TagGeometry
import LegendreP2.Proofs.G24.WheelPeriod
import LegendreP2.Proofs.G24.TagLogGrid
import LegendreP2.Interval.Log

/-! S9 PROOF §6. Round the price of each least factor upwards on a closed
logarithmic cell. The resulting square ledger only has rational and natural
inputs. Its two supports include the supports in the actual square split. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton LegendreP2.Interval Finset

def tagLogUpper (p : ℕ) : ℚ :=
  gridLogUpper p ((logBox 7 (Box.point p)).getD (Box.point 0)).hi

private theorem tagLogUpper_sound {p : ℕ} (hp : 0 < p) :
    Real.log (p : ℝ) ≤ (tagLogUpper p : ℝ) := by
  have hpos : 0 < (Box.point (p : ℚ)).lo := by
    change 0 < (p : ℚ)
    exact_mod_cast hp
  obtain ⟨J,hJ⟩ : ∃ J, logBox 7 (Box.point (p : ℚ)) = some J := by
    unfold logBox
    rw [if_pos hpos]
    exact ⟨_, rfl⟩
  have h := (logBox_sound (Box.point_sound (p : ℚ)) hJ).2
  apply gridLogUpper_sound _ _ hp
  simpa only [hJ, Option.getD_some, Rat.cast_natCast] using h

def TagCell.price (c : TagCell) (r : BandRow) (p : ℕ) : ℚ :=
  let w := max 0 (min (r.U - r.V) (tagLogUpper p / (r.tau * c.lo) - r.V))
  (⌈1048576 * w⌉₊ : ℚ) / 1048576

theorem TagCell.price_nonneg (c : TagCell) (r : BandRow) (p : ℕ) : 0 ≤ c.price r p := by
  unfold TagCell.price
  positivity

theorem TagCell.price_sound (c : TagCell) (r : BandRow) (n p : ℕ) (hp : 0 < p)
    (hlo : 0 < r.tau * c.lo)
    (hell : ((r.tau * c.lo : ℚ) : ℝ) ≤ Real.log (r.kernel n).D) :
    badPriceAt (r.kernel n) p ≤ (c.price r p : ℝ) := by
  let w := max 0 (min (r.U-r.V) (tagLogUpper p / (r.tau*c.lo) - r.V))
  have rounded : w ≤ c.price r p := by
    change w ≤ (⌈1048576 * w⌉₊ : ℚ) / 1048576
    apply (le_div_iff₀ (by norm_num)).mpr
    simpa only [mul_comm w] using (Nat.le_ceil (1048576 * w))
  apply le_trans _ (Rat.cast_le.mpr rounded)
  have hlow := (Rat.cast_pos (K := ℝ)).mpr hlo
  have hnlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hq : Real.log (p : ℝ) / Real.log (r.kernel n).D ≤
      ((tagLogUpper p / (r.tau*c.lo) : ℚ) : ℝ) := by
    rw [Rat.cast_div]
    exact (div_le_div_of_nonneg_left hnlog hlow hell).trans
      (div_le_div_of_nonneg_right (tagLogUpper_sound hp) hlow.le)
  change max 0 (min ((r.U : ℝ) - (r.V : ℝ)) (_ - (r.V : ℝ))) ≤ (w : ℝ)
  dsimp only [w]
  rw [Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_sub, Rat.cast_sub]
  exact max_le_max_left _ (min_le_min_left _ (sub_le_sub_right hq _))

def TagCell.positions (c : TagCell) (p : ℕ) : ℕ :=
  (2*c.maxN + p^2 - 1) / p^2

def TagCell.wheelPositions (c : TagCell) (p : ℕ) : ℕ :=
  (c.positions p / c.M) * c.M.totient + wheelCap c.M (c.positions p % c.M)

def TagCell.last (c : TagCell) : ℕ :=
  (c.maxN^2 + 2*c.maxN)/(c.T+1)^2

def TagCell.primeCharge (c : TagCell) (r : BandRow) (S : ℕ) : ℚ :=
  ∑ p ∈ (Nat.primesLE S).filter (c.cut < ·), (c.wheelPositions p : ℚ) * c.price r p

def TagCell.quotientCharge (c : TagCell) (r : BandRow) : ℚ :=
  ∑ j ∈ (Icc 2 c.last).filter (fun j : ℕ => c.cut < j.minFac), c.price r j.minFac

theorem TagCell.frozen_bound (c : TagCell) (r : BandRow) (n : ℕ)
    (hM : 0 < c.M) (hn : n ≤ c.maxN) (hz : (c.cut : ℝ) < (r.kernel n).z)
    (hlo : 0 < r.tau*c.lo)
    (hell : ((r.tau*c.lo : ℚ) : ℝ) ≤ Real.log (r.kernel n).D) :
    squareSplitCap n c.M c.T (r.kernel n) ≤ ((c.primeCharge r c.T + c.quotientCharge r : ℚ) : ℝ) := by
  classical
  unfold squareSplitCap
  rw [Rat.cast_add]
  apply add_le_add
  · unfold TagCell.primeCharge
    push_cast
    apply le_trans (Finset.sum_le_sum (g := fun p : ℕ =>
      (c.wheelPositions p : ℝ) * (c.price r p : ℝ)) ?_)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hm,hp⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hm, by exact_mod_cast hz.trans_le hp⟩
      · intro p _ _
        exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (c.price_nonneg r p))
    · intro p hp
      have hp' := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
      have hwidth : (2*n + p^2 - 1)/p^2 ≤ c.positions p := by
        apply Nat.div_le_div_right
        omega
      have hc := (wheelCap_mono c.M hwidth).trans (wheelCap_period_bound c.M (c.positions p) hM)
      apply mul_le_mul (by exact_mod_cast hc) (c.price_sound r n p hp' hlo hell)
        (le_max_left _ _) (Nat.cast_nonneg _)
  · unfold TagCell.quotientCharge
    push_cast
    apply le_trans (Finset.sum_le_sum (g := fun j : ℕ => (c.price r j.minFac : ℝ)) ?_)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨hj, hz'⟩ := mem_filter.mp hj
        obtain ⟨hlo',hhi⟩ := mem_Icc.mp hj
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨hlo',hhi.trans (Nat.div_le_div_right ?_)⟩, ?_⟩
        · exact Nat.add_le_add (Nat.pow_le_pow_left hn 2) (Nat.mul_le_mul_left 2 hn)
        · exact_mod_cast hz.trans_le hz'
      · intro j _ _
        exact Rat.cast_nonneg.mpr (c.price_nonneg r j.minFac)
    · intro j hj
      exact c.price_sound r n j.minFac (Nat.minFac_pos _) hlo hell

end LegendreP2.Proofs.G24
