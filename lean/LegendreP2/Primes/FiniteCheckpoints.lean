import LegendreP2.Primes.FiniteGridStart
/-! Read the 60001 anchor and the threshold value from certified grid states. -/
set_option maxRecDepth 8192
namespace LegendreP2.Primes
theorem anchor_from_state (init : point59874.State) : (2994996599809844:ℝ) ≤ 1125899906842624 * primeH 60000 ∧
    (1125899906842624:ℝ) * primeH 60000 ≤ 2994996599869845 := by
  have s := init.prefix_eq
  change fixedBlock gridScale 1510 bridgeMask 0 59874 = _ at s
  have ha := (bridgeSum_eq gridScale 59874 127 (by decide)).symm.trans
    (show bridgeSum gridScale 59874 127 = 169049410238 by decide +kernel)
  have hb := fixedBlock_append gridScale 1510 bridgeMask 0 59874 127
  simp only [Nat.zero_add] at hb
  conv_rhs at hb => rw [s, ha]
  have h := fixedBlock_primeH (q := gridScale) (b := 1510) (n := 60000) (by decide) (by decide)
  rw [bridgeMask_eq, hb] at h
  norm_num [gridScale, point59874] at h ⊢
  exact h

theorem threshold_from_state (init : point2278383.State) : (3316055052661415:ℝ) ≤ 1125899906842624 * primeH 2278383 ∧
    (1125899906842624:ℝ) * primeH 2278383 ≤ 3316055054939799 := by
  have s := init.prefix_eq
  change fixedBlock gridScale 1510 bridgeMask 0 2278383 = 3316055052661415 at s
  have hp : blockPrime 1510 bridgeMask 2278383 = false := by decide +kernel
  have h := fixedBlock_primeH (q := gridScale) (b := 1510) (n := 2278383) (by decide) (by decide)
  rw [bridgeMask_eq, fixedBlock, Nat.zero_add, s, hp] at h
  norm_num [gridScale] at h ⊢
  exact h

end LegendreP2.Primes
