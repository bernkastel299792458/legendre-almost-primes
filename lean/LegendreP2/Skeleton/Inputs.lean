import LegendreP2.Statement

/-! Dusart (2018), p. 243, Thm 5.6 and the prime estimates used in the ledgers.
L0b/INPUTS.md §§2–3. All cutoffs are real; inclusive and strict sums differ
at a prime. The finite part of the reduction stops at 2278383. -/

namespace LegendreInputs
noncomputable section

def primeH (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹
def primesLT (x : ℝ) : Finset ℕ := Nat.primesBelow ⌈x⌉₊
def Hleft (x : ℝ) : ℝ := ∑ p ∈ primesLT x, (p : ℝ)⁻¹
def V (x : ℝ) : ℝ := ∏ p ∈ primesLT x, (1 - (p : ℝ)⁻¹)
def mertensConstant : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' p : {p : ℕ // Nat.Prime p}, (Real.log (1 - (p.val : ℝ)⁻¹) + (p.val : ℝ)⁻¹)
def center (x : ℝ) : ℝ := Real.log (Real.log x) + mertensConstant
def reciprocalBound (c x : ℝ) : Prop := |primeH x - center x| ≤ c / (Real.log x)^3
def Dusart56 : Prop := ∀ x : ℝ, 2278383 ≤ x → reciprocalBound (1/5) x
def productNorm (x : ℝ) : ℝ := Real.exp Real.eulerMascheroniConstant * Real.log x * V x
def endpointBudget (s c : ℝ) : Prop :=
  ∀ x : ℝ, Real.exp s ≤ x → |Hleft x - center x| ≤ c / (Real.log x)^3
def productUpper : Prop :=
  ∀ x : ℝ, 1 < x → productNorm x ≤ 1 + 1 / (2 * (Real.log x)^2)
def productLower : Prop :=
  ∀ x : ℝ, 285 ≤ x → 1 - 1 / (2 * (Real.log x)^2) ≤ productNorm x
def dimension (vMin K : ℝ) : Prop :=
  ∀ u v : ℝ, 3 ≤ u → u ≤ v → vMin ≤ v → productNorm u < K * productNorm v
def countUpper : Prop := ∀ x : ℝ, 1 < x →
  (Nat.primeCounting ⌊x⌋₊ : ℝ) < 63/50 * x / Real.log x
def halfBoxBound : Prop := ∀ U b : ℝ, 23 ≤ b → b ≤ Real.log (U/2) → 0 < U →
  (((primesLT U).card : ℝ) - (primesLT (U/2)).card) ≤ U * (1/(2*b) + (42/100)/b^3)

/-- Atomic outputs of the segmented sieve to T. Tests take one-sided limits
at every prime jump, and include T and the internal thresholds. -/
structure FinitePrimeChecks : Prop where
  recip : ∀ x s c : ℝ, (s = 7 ∧ c = 5/2 ∨ s = 11 ∧ c = 1) →
    Real.exp s ≤ x → x ≤ 2278383 → |Hleft x - center x| ≤ c / (Real.log x)^3
  upper : ∀ x : ℝ, 1 < x → x ≤ 2278383 → productNorm x ≤ 1 + 1/(2*(Real.log x)^2)
  lower : ∀ x : ℝ, 285 ≤ x → x ≤ 2278383 → 1 - 1/(2*(Real.log x)^2) ≤ productNorm x
  maxF : ∀ u : ℝ, 3 ≤ u → u ≤ 2278383 → productNorm u ≤ 1
  ratio : ∀ u v : ℝ, 3 ≤ u → u ≤ v → 463181 ≤ v → v ≤ 2278383 →
    productNorm u < (100027/100000) * productNorm v
  count : ∀ x : ℝ, 1 < x → x ≤ 2278383 →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < 63/50 * x / Real.log x
  countT : Nat.primeCounting 2278383 = 168064

structure PrimeEstimates : Prop where
  h7 : endpointBudget 7 (5/2)
  h11 : endpointBudget 11 1
  h23 : endpointBudget 23 (21/100)
  upper : productUpper
  lower : productLower
  expLower : ∀ x : ℝ, 1 < x → Real.exp (-|Hleft x - center x|) ≤ productNorm x
  dim : dimension 463181 (100027/100000)
  count : countUpper
  halfBox : halfBoxBound

/-- I1 · L0b/INPUTS.md §3 steps 1,4–6; check_inputs.py. Depends on finite
sieve / interval arithmetic (C0–C2). 1500–3500 lines, high. -/
theorem finitePrimeChecks : FinitePrimeChecks := by sorry

/-- I2 · L0b/INPUTS.md §3, steps 1,3 (T is composite). Depends on the given
inclusive tail and the finite checks. 120–320 lines, medium. -/
theorem endpointTiers (h : Dusart56) (f : FinitePrimeChecks) :
    endpointBudget 7 (5/2) ∧ endpointBudget 11 1 ∧ endpointBudget 23 (21/100) := by sorry

/-- I3 · L0b/INPUTS.md §3 step 4. Euler product and telescoping integer tail.
Independent of all distribution estimates. 350–800 lines, high. -/
theorem productCorrection (x : ℝ) (hx : 1 < x) :
    let q := Real.log (productNorm x) + (Hleft x - center x)
    0 ≤ q ∧ q ≤ 1 / (2 * (x-1)) := by sorry

/-- I4 · L0b/INPUTS.md §3 steps 4–5, Dusart alternative. Depends on I1,I3
and the inclusive tail. Mixed u ≤ T < v is a separate case. 500–1400 lines, high. -/
theorem productEstimates (h : Dusart56) (f : FinitePrimeChecks)
    (corr : ∀ x : ℝ, 1 < x →
      0 ≤ Real.log (productNorm x) + (Hleft x - center x) ∧
      Real.log (productNorm x) + (Hleft x - center x) ≤ 1 / (2 * (x-1))) :
    productUpper ∧ productLower ∧
    (∀ x : ℝ, 1 < x → Real.exp (-|Hleft x - center x|) ≤ productNorm x) ∧
    dimension 463181 (100027/100000) := by sorry

/-- I5 · L0b/INPUTS.md §3 step 6. Inclusive Abel summation with boundary
π(T). Depends on I1,Dusart56. 350–750 lines, high. -/
theorem globalPrimeCount (h : Dusart56) (f : FinitePrimeChecks) : countUpper := by sorry

/-- I6 · S2/PRIME.md, L0b/INPUTS.md §2A. Strict half-open [U/2,U),
partial summation of t dH. Depends on I2 (23 tier). 180–420 lines, medium. -/
theorem halfBoxEstimate (h : endpointBudget 23 (21/100)) : halfBoxBound := by sorry

theorem derive (h : Dusart56) : PrimeEstimates := by
  obtain ⟨a,b,c⟩ := endpointTiers h finitePrimeChecks
  obtain ⟨u,l,e,d⟩ := productEstimates h finitePrimeChecks productCorrection
  exact ⟨a,b,c,u,l,e,d,globalPrimeCount h finitePrimeChecks,halfBoxEstimate c⟩

end
end LegendreInputs
