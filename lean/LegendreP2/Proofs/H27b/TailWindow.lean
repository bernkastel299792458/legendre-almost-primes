import LegendreP2.Proofs.H27b.TailBridge
import LegendreP2.Proofs.H27b.TailPaid

/-! S5 U1a/U1b. At every tail window, pay the actual Fourier shell price
of each subset of the coarse prime band. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset
theorem cell_budget (pe : LegendreInputs.PrimeEstimates) (m : Bool) (c : S5Cell)
    (hmem : c ∈ cells m) (n : ℕ) (hn : 1 ≤ n) (hc : (s5Row 8).Contains (logX n))
    (P : Finset ℕ) (hP : P ⊆ axisPrimes ((s5Row 8).cut n c.lo) ((s5Row 8).cut n c.hi)) :
    (amplitude m c:ℝ) * bandShellPrice P
      ((10331/100000)*Real.exp ((rootLevel (s5Row 8) c:ℝ)*logX n)) ((s5Row 8).cut n c.hi)
      n (rootFrequency n c) ≤ (s5Row 8).unitMass n*(fee m c:ℝ) := by
  have hL : 950 ≤ logX n := by
    simpa only [show (s5Row 8).lo=950 from rfl,Rat.cast_ofNat] using hc.1
  apply cell_budget_of_charge pe m c hmem n hn hc _ P hP
  cases m
  · exact rootCharges c hmem _ hL
  · exact markedCharges c hmem _ hL

end LegendreP2.Proofs.H27b.Tail
