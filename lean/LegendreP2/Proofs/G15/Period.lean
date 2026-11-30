import LegendreP2.Skeleton.SieveSquare

/-! S7 JOINT_PROOF §I and S8 SMOOTH_PROOF, periodic prefix bounds.
The prefixes contain exactly the positive integers through their endpoint.
The two finite extrema include the empty prefix and the full period. -/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G15

def positivePrefix (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, f (k + 1)

private theorem prefix_period_add (f : ℕ → ℝ) (M n : ℕ)
    (hf : Function.Periodic f M) :
    positivePrefix f (M + n) = positivePrefix f M + positivePrefix f n := by
  unfold positivePrefix
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show M + k + 1 = (k + 1) + M by omega, hf]

/-- An affine prefix bound extends to every integer once the slope covers
the full-period mean and the intercept covers the prefixes of one period. -/
theorem periodic_prefix_bound (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hf : Function.Periodic f M) (a b : ℝ)
    (hfull : positivePrefix f M ≤ a * M)
    (hpart : ∀ k ≤ M, positivePrefix f k ≤ a * k + b) (n : ℕ) :
    positivePrefix f n ≤ a * n + b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ M
    · exact hpart n hn
    have hsplit : n = M + (n - M) := by omega
    have hcast : (n : ℝ) = (M : ℝ) + ((n - M : ℕ) : ℝ) := by exact_mod_cast hsplit
    calc
      positivePrefix f n = positivePrefix f M + positivePrefix f (n - M) :=
        (congrArg (positivePrefix f) hsplit).trans (prefix_period_add f M (n - M) hf)
      _ ≤ a * M + (a * ((n - M : ℕ) : ℝ) + b) :=
        add_le_add hfull (ih (n - M) (by omega))
      _ = a * n + b := by rw [hcast]; ring

def periodMean (f : ℕ → ℝ) (M : ℕ) : ℝ := positivePrefix f M / M

def maxPrefixExcess (f : ℕ → ℝ) (M : ℕ) : ℝ :=
  (range (M + 1)).sup' (by simp) fun k => positivePrefix f k - periodMean f M * k

def maxPrefixMean (f : ℕ → ℝ) (M : ℕ) : ℝ :=
  (range (M + 1)).sup' (by simp) fun k => positivePrefix f k / k

theorem periodic_prefix_le_excess (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hf : Function.Periodic f M) (n : ℕ) :
    positivePrefix f n ≤ periodMean f M * n + maxPrefixExcess f M := by
  apply periodic_prefix_bound f M hM hf
  · exact (div_mul_cancel₀ _ (by exact_mod_cast hM.ne' : (M : ℝ) ≠ 0)).symm.le
  · intro k hk
    have h : positivePrefix f k - periodMean f M * k ≤ maxPrefixExcess f M :=
      Finset.le_sup' (fun i => positivePrefix f i - periodMean f M * i)
        (Finset.mem_range_succ_iff.mpr hk)
    linarith

theorem periodic_prefix_le_mean (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hf : Function.Periodic f M) (n : ℕ) :
    positivePrefix f n ≤ maxPrefixMean f M * n := by
  have part (k : ℕ) (hk : k ≤ M) : positivePrefix f k ≤ maxPrefixMean f M * k := by
    by_cases h0 : k = 0
    · simp [h0, positivePrefix]
    have h : positivePrefix f k / k ≤ maxPrefixMean f M :=
      Finset.le_sup' (fun i => positivePrefix f i / i) (Finset.mem_range_succ_iff.mpr hk)
    exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h0 : 0 < (k : ℝ))).mp h
  simpa using periodic_prefix_bound f M hM hf (maxPrefixMean f M) 0
    (part M le_rfl) (by simpa using part) n

/-- The four small primes occur with their prescribed first powers. All
integers divisible by one of the four prime squares receive weight zero. -/
def wheelValue (j d n : ℕ) : ℝ :=
  if n.gcd 210 = d ∧ ¬ 4 ∣ n ∧ ¬ 9 ∣ n ∧ ¬ 25 ∣ n ∧ ¬ 49 ∣ n then classWeight j d else 0

theorem wheelValue_periodic (j d : ℕ) : Function.Periodic (wheelValue j d) (210 ^ 2) := by
  intro n
  have shift (q : ℕ) (hq : q ∣ 210 ^ 2) : q ∣ n + 210 ^ 2 ↔ q ∣ n := Nat.dvd_add_left hq
  simp only [wheelValue, Nat.gcd_add_right_left_of_dvd n (by decide : 210 ∣ 210 ^ 2),
    shift 4 (by decide), shift 9 (by decide), shift 25 (by decide), shift 49 (by decide)]

theorem wheel_prefix_bounds (j d n : ℕ) :
    positivePrefix (wheelValue j d) n ≤ min
      (maxPrefixMean (wheelValue j d) (210 ^ 2) * n)
      (periodMean (wheelValue j d) (210 ^ 2) * n + maxPrefixExcess (wheelValue j d) (210 ^ 2)) :=
  le_min (periodic_prefix_le_mean _ _ (by decide) (wheelValue_periodic j d) n)
    (periodic_prefix_le_excess _ _ (by decide) (wheelValue_periodic j d) n)

/-- Number of positive integers through `n` coprime to the wheel. -/
def coprimePrefix : ℕ → ℕ
  | 0 => 0
  | n + 1 => coprimePrefix n + if (n + 1).Coprime 210 then 1 else 0

theorem positivePrefix_coprime (n : ℕ) :
    positivePrefix (fun k => if k.Coprime 210 then 1 else 0) n = (coprimePrefix n : ℝ) := by
  induction n with
  | zero => simp [positivePrefix, coprimePrefix]
  | succ n ih =>
    unfold positivePrefix at ih ⊢
    rw [sum_range_succ, ih, coprimePrefix]
    by_cases h : (n + 1).Coprime 210 <;> simp [h]

set_option maxRecDepth 8000 in
theorem coprimePrefix_period (n : ℕ) : coprimePrefix (n + 210) = coprimePrefix n + 48 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change coprimePrefix (n + 210) + (if (n + 210 + 1).Coprime 210 then 1 else 0) =
      (coprimePrefix n + (if (n + 1).Coprime 210 then 1 else 0)) + 48
    rw [ih, show n + 210 + 1 = n + 1 + 210 by omega]
    simp only [Nat.coprime_add_self_left]
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coprimePrefix_block : ∀ k : Fin 211,
    35 * coprimePrefix k ≤ 8 * k.val + 53 ∧ 8 * k.val ≤ 35 * coprimePrefix k + 45 := by
  decide

/-- At integral right endpoints the error from density 8/35, scaled by 35,
ranges from −45 to 53. Both constants follow from one period. -/
theorem coprimePrefix_band (n : ℕ) :
    35 * coprimePrefix n ≤ 8 * n + 53 ∧ 8 * n ≤ 35 * coprimePrefix n + 45 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 210
    · exact coprimePrefix_block ⟨n, by omega⟩
    have hsmall := ih (n - 210) (by omega)
    have hsplit : n = (n - 210) + 210 := by omega
    have hc := (congrArg coprimePrefix hsplit).trans (coprimePrefix_period (n - 210))
    omega

/-- 35 times the coprime count minus the linear main term at either side
of an integer jump. The left-hand value at zero is also zero. -/
def wheelJumpError (n : ℕ) (after : Bool) : ℤ :=
  35 * (coprimePrefix (if after then n else n - 1) : ℤ) - 8 * (n : ℤ)

theorem wheelJumpError_bounds (n : ℕ) (after : Bool) :
    -53 ≤ wheelJumpError n after ∧ wheelJumpError n after ≤ 53 := by
  have h := coprimePrefix_band n
  have hprev := coprimePrefix_band (n - 1)
  cases after <;> simp only [wheelJumpError, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem wheelJumpError_oscillation (n m : ℕ) (s t : Bool) :
    |wheelJumpError n s - wheelJumpError m t| ≤ 106 := by
  have hn := wheelJumpError_bounds n s
  have hm := wheelJumpError_bounds m t
  rw [abs_le]
  omega

set_option maxRecDepth 8000 in
theorem wheelJumpError_extrema : wheelJumpError 199 true = 53 ∧ wheelJumpError 11 false = -53 := by
  decide

end LegendreP2.Proofs.G15
