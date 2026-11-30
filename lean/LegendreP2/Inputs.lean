import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-! F8, L0b §2. Dusart 5.6 and the prime estimates used by the certificate. -/
namespace LegendreP2

def primesLE (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

noncomputable def primeH (x : ℝ) : ℝ :=
  ∑ p ∈ primesLE ⌊x⌋₊, (p : ℝ)⁻¹

noncomputable def mertensConstant : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' p : {p : ℕ // Nat.Prime p},
      (Real.log (1 - ((p.val : ℝ)⁻¹)) + (p.val : ℝ)⁻¹)

noncomputable def reciprocalBound (c x : ℝ) : Prop :=
  |primeH x - Real.log (Real.log x) - mertensConstant| ≤ c / (Real.log x)^3

/-- Dusart (2018), Theorem 5.6, journal p. 243. -/
def Dusart56 : Prop :=
  ∀ x : ℝ, 2278383 ≤ x → reciprocalBound (1 / 5) x

-- Derived certificate interfaces. These are proof goals of the reduction.
noncomputable def primesLT (x : ℝ) : Finset ℕ := by
  classical
  exact (primesLE ⌊x⌋₊).filter (fun p => (p : ℝ) < x)

noncomputable def Hleft (x : ℝ) : ℝ := ∑ p ∈ primesLT x, (p : ℝ)⁻¹
noncomputable def V (x : ℝ) : ℝ := ∏ p ∈ primesLT x, (1 - (p : ℝ)⁻¹)
noncomputable def productNorm (x : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log x * V x

def endpointBudget (s c : ℝ) : Prop :=
  ∀ x : ℝ, Real.exp s ≤ x →
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ c / (Real.log x)^3

def productUpper : Prop := ∀ x : ℝ, 1 < x →
  productNorm x ≤ 1 + 1 / (2 * (Real.log x)^2)
def productLower : Prop := ∀ x : ℝ, 285 ≤ x →
  1 - 1 / (2 * (Real.log x)^2) ≤ productNorm x
def dimension (vMin K : ℝ) : Prop := ∀ u v : ℝ, 3 ≤ u → u ≤ v → vMin ≤ v →
  productNorm u < K * productNorm v
def countUpper : Prop := ∀ x : ℝ, 1 < x →
  (Nat.primeCounting ⌊x⌋₊ : ℝ) < (63 / 50 : ℝ) * x / Real.log x

/-- Only the part outside the domain of Theorem 5.6. -/
def finiteEndpoint (s c : ℝ) : Prop := ∀ x : ℝ, Real.exp s ≤ x → x < 2278383 →
  |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ c / (Real.log x)^3

/-- The half-open cell includes its left endpoint and excludes its right endpoint. -/
def cellBudget (s c : ℝ) : Prop := ∀ a b : ℝ, Real.exp s ≤ a → a ≤ b →
  |(Hleft b - Hleft a) - Real.log (Real.log b / Real.log a)| ≤ c / (Real.log a)^3

def finiteProductUpper : Prop := ∀ x : ℝ, 1 < x → x < 2278383 →
  productNorm x ≤ 1 + 1 / (2 * (Real.log x)^2)

def finiteProductLower : Prop := ∀ x : ℝ, 285 ≤ x → x < 2278383 →
  1 - 1 / (2 * (Real.log x)^2) ≤ productNorm x

def finiteDimension (vMin K : ℝ) : Prop := ∀ u v : ℝ, 3 ≤ u → u ≤ v →
  vMin ≤ v → v < 2278383 → productNorm u < K * productNorm v

def finiteMaximum : Prop := ∀ u : ℝ, 3 ≤ u → u < 2278383 → productNorm u ≤ 1

end LegendreP2
