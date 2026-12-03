import PrimeAlternative.ExactRayAC
import MaskLegacyMeanAxisReceipt

namespace PrimeAlternative.K1Ray
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Next.Wide DC950_0
noncomputable section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem frozen_head : ∀ d∈(210:ℕ).divisors, ∀ j∈range 12,
    ((d:ℚ)/d.totient)^2*(meanAxisCap d j*(2143/2000)) ≤ (55*ge58Amplitude d j)^2 := by
  decide +kernel

def frozen_mean : ExactMean where
  cap d j := (meanAxisCap d j:ℝ)
  receipt R C r := by
    intro k j N bin J axis
    apply meanAxisReceipt (k.gcd 210) j (Nat.gcd_dvd_right ..) bin R C k N J r rfl
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using axis
  head d hd j hj := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (frozen_head d hd j (mem_range.mpr hj))
    push_cast at h
    rw [geDataWeight,if_pos hj]
    push_cast
    convert h using 1 <;> ring

/-- All moving frequencies on the eight registered full-support ge² jobs, from the original ray origin. -/
theorem paid_nonzero (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows)
    (ly : v.layout=.ge) : NonzeroJob v.layout r (B v) v.rad v.kappa (cap v) := by
  intro n hn hc
  exact exact_AC frozen_mean (PrimeAlternative.PrimeBand.expBlockReciprocal_of_pe pe) v hv ly n hn hc

theorem paid_oscillation (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows)
    (ly : v.layout=.ge) : OscillationJob r (job v.idx) :=
  DC950_0.osc pe v hv (paid_nonzero pe v hv ly)

#print axioms paid_nonzero
#print axioms paid_oscillation
end
end PrimeAlternative.K1Ray
