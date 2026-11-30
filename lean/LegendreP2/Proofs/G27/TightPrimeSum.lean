import LegendreP2.Proofs.G27.Tight

/-! S7 EXTENSION_PROOF §4. Exact evaluation of the prime-axis sum of
step heights by strict-prefix differences. This includes jumps at actual
integer primes on the internal edges. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def tightPrimeSteps {N : ℕ} (n : ℕ) (height : TightCell (N+1) → ℚ) (a : ℚ) :
    List (TightCell (N+1)) → ℝ
  | [] => 0
  | c :: cs => (height c : ℝ) *
      (LegendreInputs.Hleft (tightRow.cut n c.hi) - LegendreInputs.Hleft (tightRow.cut n a)) +
      tightPrimeSteps n height c.hi cs

def tightFits {N : ℕ} (a : ℚ) (cs : List (TightCell (N+1))) (stop : ℚ) : Bool :=
  match cs with
  | [] => decide (a = stop)
  | c :: tail => decide (a < c.hi) && tightFits c.hi tail stop

private theorem fits_le {N : ℕ} {a stop : ℚ} {cs : List (TightCell (N+1))}
    (hf : tightFits a cs stop = true) : a ≤ stop := by
  induction cs generalizing a with
  | nil => simpa [tightFits] using (of_decide_eq_true hf : a = stop).le
  | cons c cs ih =>
    simp only [tightFits, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.1.le.trans (ih hf.2)

private theorem mem_axis {a b : ℝ} {p : ℕ} :
    p ∈ axisPrimes a b ↔ p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) < b := by
  simp only [axisPrimes, LegendreInputs.primesLT, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

private theorem axis_split (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ p ∈ axisPrimes a c, f p =
    (∑ p ∈ axisPrimes a b, f p) + ∑ p ∈ axisPrimes b c, f p := by
  classical
  have hu : axisPrimes a c = axisPrimes a b ∪ axisPrimes b c := by
    ext p
    simp only [mem_union, mem_axis]
    grind
  rw [hu]
  apply sum_union
  rw [Finset.disjoint_left]
  intro p h1 h2
  exact (not_lt.mpr (mem_axis.mp h2).2.1) (mem_axis.mp h1).2.2

private theorem strict_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    LegendreInputs.Hleft b - LegendreInputs.Hleft a = ∑ p ∈ axisPrimes a b, (p:ℝ)⁻¹ := by
  have h (t : ℝ) : axisPrimes 0 t = LegendreInputs.primesLT t := by
    apply Finset.filter_true_of_mem
    intro p _
    positivity
  have hs := axis_split 0 a b ha hab (fun p => (p:ℝ)⁻¹)
  rw [h, h] at hs
  unfold LegendreInputs.Hleft
  linarith

private theorem tightCut_mono (n : ℕ) (hc : tightRow.Contains (logX n)) :
    Monotone (tightRow.cut n) := by
  intro a b hab
  apply Real.rpow_le_rpow_of_exponent_le _ (Rat.cast_le.mpr hab)
  change 1 ≤ Real.exp ((tightRow.tau:ℝ)*logX n)
  apply Real.one_le_exp_iff.mpr
  have ht : tightRow.tau = 13/25 := rfl
  have hl : tightRow.lo = 339 := rfl
  have h := hc.1
  rw [hl] at h
  rw [ht]
  push_cast
  apply mul_nonneg (by norm_num)
  exact le_trans (by norm_num) h

theorem tightPrimeSteps_eq {N : ℕ} (n : ℕ) (height : TightCell (N+1) → ℚ)
    (a : ℚ) (cs : List (TightCell (N+1))) (stop : ℚ) (hf : tightFits a cs stop = true)
    (hc : tightRow.Contains (logX n)) :
    tightPrimeSteps n height a cs = ∑ p ∈ axisPrimes (tightRow.cut n a) (tightRow.cut n stop),
      (height (tightPrice cs n p) : ℝ) / p := by
  classical
  induction cs generalizing a with
  | nil =>
    have he : a = stop := of_decide_eq_true hf
    subst a
    have hempty : axisPrimes (tightRow.cut n stop) (tightRow.cut n stop) = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false, mem_axis]
      grind
    simp [tightPrimeSteps, hempty]
  | cons c cs ih =>
    simp only [tightFits, Bool.and_eq_true, decide_eq_true_eq] at hf
    have h1 := tightCut_mono n hc hf.1.le
    have h2 := tightCut_mono n hc (fits_le hf.2)
    have ha : 0 ≤ tightRow.cut n a := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
    rw [tightPrimeSteps, strict_mass ha h1, Finset.mul_sum, ih c.hi hf.2,
      axis_split (tightRow.cut n a) (tightRow.cut n c.hi) (tightRow.cut n stop) h1 h2]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      have h := (mem_axis.mp hp).2.2
      simp [tightPrice,h,div_eq_mul_inv]
    · apply Finset.sum_congr rfl
      intro p hp
      have h := not_lt.mpr (mem_axis.mp hp).2.1
      simp [tightPrice,h]

end LegendreP2.Proofs.G27
